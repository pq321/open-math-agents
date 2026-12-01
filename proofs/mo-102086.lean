import OMAStatements.S_mo_102086

/-!
# Proof of the Hamming coverage distribution recurrence

Credit: @pq321
-/

namespace OMA.S_mo_102086

variable {α β : Type}

theorem tuples_length {α : Type} (xs : List α) (n : Nat) :
    (tuples xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    let ys := tuples xs n
    have blocks (as : List α) :
        (as.flatMap fun a => ys.map (a :: ·)).length = as.length * ys.length := by
      induction as with
      | nil => simp
      | cons a as h => simp [h, Nat.succ_mul, Nat.add_comm]
    exact (blocks xs).trans (by simp [ys, ih, Nat.pow_succ, Nat.mul_comm])

private theorem filter_tuples {α : Type} (xs : List α) (n : Nat) (ok : α → Bool) :
    (tuples xs n).filter (fun s => s.all ok) = tuples (xs.filter ok) n := by
  induction n with
  | zero => simp [tuples]
  | succ n ih =>
    let ys := tuples xs n
    have blocks (as : List α) :
        (as.flatMap fun a => ys.map (a :: ·)).filter (fun s => s.all ok) =
        (as.filter ok).flatMap fun a => (ys.filter (fun s => s.all ok)).map (a :: ·) := by
      induction as with
      | nil => simp
      | cons a as h =>
        cases ha : ok a <;>
          simp [List.filter_append, List.filter_map, List.all_cons, ha, h, Function.comp_def]
    exact (blocks xs).trans (by simp [ys, ih, tuples])

private theorem count_split (near : α → β → Bool) (ss : List (List α)) (t : β)
    (ts : List β) (h : Nat) :
    let miss := ss.filter (fun s => !(covered near s t))
    histogram near ss (t::ts) (h+1) + histogram near miss ts h =
      histogram near miss ts (h+1) + histogram near ss ts h := by
  induction ss with
  | nil => simp [histogram]
  | cons s ss ih =>
    dsimp only at ih ⊢
    unfold histogram at ih ⊢
    cases ht : covered near s t <;>
      simp [List.countP_cons, ht] at * <;> omega

private theorem count_zero (near : α → β → Bool) (ss : List (List α)) (t : β)
    (ts : List β) :
    histogram near ss (t::ts) 0 =
      histogram near (ss.filter (fun s => !(covered near s t))) ts 0 := by
  induction ss with
  | nil => simp [histogram]
  | cons s ss ih =>
    unfold histogram at ih ⊢
    cases ht : covered near s t <;> simp [List.countP_cons, ht] at * <;> omega

theorem ways_correct (near : α → β → Bool) (m : Nat) (centers : List α)
    (targets : List β) (h : Nat) :
    ways near m centers targets h = histogram near (tuples centers m) targets h := by
  induction targets generalizing centers h with
  | nil =>
    cases h <;> simp [ways, histogram, tuples_length]
  | cons t ts ih =>
    let away := centers.filter fun a => !(near a t)
    have miss : (tuples centers m).filter (fun s => !(covered near s t)) = tuples away m := by
      simpa [covered, List.all_eq_not_any_not, away] using
        filter_tuples centers m (fun a => !(near a t))
    cases h with
    | zero => simpa [ways, ih, miss, away] using (count_zero near (tuples centers m) t ts).symm
    | succ h =>
      have balance := count_split near (tuples centers m) t ts h
      dsimp only at balance
      rw [miss] at balance
      have sub : histogram near (tuples away m) ts h ≤ histogram near (tuples centers m) ts h := by
        rw [← miss]
        unfold histogram
        induction tuples centers m with
        | nil => simp
        | cons s ss hs =>
          cases ht : covered near s t <;> simp [List.countP_cons, ht] at * <;> omega
      simp only [ways, ih]
      change histogram near (tuples away m) ts (h+1) +
        (histogram near (tuples centers m) ts h - histogram near (tuples away m) ts h) = _
      omega

theorem sample_count (q length draws : Nat) :
    (tuples (words q length) draws).length = (q ^ length) ^ draws := by
  simp [words, tuples_length]

theorem hamming_distribution (q length radius draws h : Nat) :
    let ws := words q length
    let near := fun a t => decide (hamming a t ≤ radius)
    ways near draws ws ws h = histogram near (tuples ws draws) ws h := by
  exact ways_correct ..

end OMA.S_mo_102086

theorem OMA.solution : type_of% @OMA.S_mo_102086.main := by
  intro q length radius draws h
  exact ⟨OMA.S_mo_102086.hamming_distribution q length radius draws h,
    OMA.S_mo_102086.sample_count q length draws⟩
