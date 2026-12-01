import Mathlib.Init

/-!
# Exact coverage counts for uniform independent Hamming-ball centers

Source: https://mathoverflow.net/questions/102086
Credit: @pq321

Each ordered sample has the same probability. The count divided by the sample
space size gives the probability of covering exactly h words.
-/

namespace OMA.S_mo_102086

def tuples {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (tuples alphabet n).map (a :: ·)

variable {α β : Type}

def covered (near : α → β → Bool) (s : List α) (t : β) : Bool :=
  s.any (fun a => near a t)

def histogram (near : α → β → Bool) (samples : List (List α)) (targets : List β) (h : Nat) :=
  samples.countP (fun s => targets.countP (covered near s) == h)

/-- Count all ordered draws that cover exactly h targets by deleting one target at a time. -/
def ways (near : α → β → Bool) (m : Nat) (centers : List α) : List β → Nat → Nat
  | [], h => if h = 0 then centers.length ^ m else 0
  | t :: ts, 0 => ways near m (centers.filter fun a => !(near a t)) ts 0
  | t :: ts, h+1 =>
    let away := centers.filter fun a => !(near a t)
    ways near m away ts (h+1) + (ways near m centers ts h - ways near m away ts h)

def hamming {α : Type} [BEq α] (x y : List α) :=
  (x.zip y).countP (fun pair => pair.1 != pair.2)

def words (q length : Nat) := tuples (List.range q) length

theorem main : ∀ q length radius draws h : Nat,
    let ws := words q length
    let near := fun a t => decide (hamming a t ≤ radius)
    ways near draws ws ws h = histogram near (tuples ws draws) ws h ∧
      (tuples ws draws).length = (q ^ length) ^ draws := by
  sorry

end OMA.S_mo_102086
