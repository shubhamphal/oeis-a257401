module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Sign

@[expose] public section

namespace OeisA257401

open Function


/-- A face specifies an axis and its positive or negative side. -/
abbrev Face := Fin 3 × Bool

/-- A sticker position specifies its cubie's coordinates and its facing.
Nonexterior positions have no sticker. -/
abbrev StickerPosition (n : ℕ) := (Fin 3 → Fin n) × Face

/-- A partial sticker coloring of the `n x n x n` cube. -/
abbrev Coloring (n : ℕ) := StickerPosition n → Option Face

/-- The canonical solved coloring, assigning `some face` to each exterior sticker and `none`
to nonexterior positions. -/
def solvedColoring (n : ℕ) : Coloring n := fun (pos, face) =>
  let exterior := if face.2 then (pos face.1).val + 1 = n else (pos face.1).val = 0
  if exterior then some face else none

/-- A state is solved when each face is uniform and the six colors differ. -/
def IsSolved {n : ℕ} (state : Coloring n) : Prop :=
  ∃ colors : Equiv.Perm Face, ∀ s, state s = (solvedColoring n s).map colors

/-- Rotate one slice by 90 degrees, acting on both the cubie location and
the orientation of its stickers. -/
def quarterTurn {n : ℕ} (axis : Fin 3) (layer : Fin n)
    (s : StickerPosition n) : StickerPosition n :=
  if s.1 axis = layer then
    let u := axis + 1
    let v := axis + 2
    let position := fun i =>
      if i = u then (s.1 v).rev else if i = v then s.1 u else s.1 i
    let face :=
      if s.2.1 = u then (v, s.2.2) else if s.2.1 = v then (u, !s.2.2) else s.2
    (position, face)
  else s

/-- A single slice move in the half-turn slice metric (`turns` represents 1, 2, or 3 quarter
turns of `layer` orthogonal to `axis`). -/
structure Move (n : ℕ) where
  /-- Coordinate axis orthogonal to the rotated slice. -/
  axis : Fin 3
  /-- Slice index along `axis`. -/
  layer : Fin n
  /-- Quarter-turn count minus one (`0`, `1`, `2` correspond to 90, 180, 270 degrees). -/
  turns : Fin 3

/-- Apply one slice move to a coloring by precomposition. -/
def applyMove {n : ℕ} (state : Coloring n) (move : Move n) : Coloring n :=
  state ∘ (quarterTurn move.axis move.layer)^[move.turns.val + 1]

/-- Least number of moves to get from a reachable state to a solved one. -/
noncomputable def solveDistance {n : ℕ} (state : Coloring n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), moves.length = d ∧
    IsSolved (moves.foldl applyMove state)}

/-- Worst-case half-turn slice distance (God's number) of the `n x n x n` Rubik's cube. -/
noncomputable def diameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    solveDistance (moves.foldl applyMove (solvedColoring n)) = d}

/-- Predicate selecting strict quarter-turns (90 or 270 degrees, excluding 180-degree turns). -/
def Move.IsQuarterTurn {n : ℕ} (move : Move n) : Prop :=
  move.turns.val = 0 ∨ move.turns.val = 2

/-- Least number of quarter-turn slice moves from a state to a solved one. -/
noncomputable def quarterTurnSolveDistance {n : ℕ} (state : Coloring n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), (∀ m ∈ moves, m.IsQuarterTurn) ∧
    moves.length = d ∧ IsSolved (moves.foldl applyMove state)}

/-- Worst-case quarter-turn slice distance of the `n x n x n` Rubik's cube. -/
noncomputable def quarterTurnDiameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    quarterTurnSolveDistance (moves.foldl applyMove (solvedColoring n)) = d}

/-- Exterior sticker positions lying on the boundary of the `n x n x n` cube. -/
def IsExterior {n : ℕ} (s : StickerPosition n) : Prop :=
  if s.2.2 then (s.1 s.2.1).val + 1 = n else (s.1 s.2.1).val = 0

/-- Apply one slice move to a sticker-position map by right composition. -/
def applyPermMove {n : ℕ} (g : StickerPosition n → StickerPosition n)
    (move : Move n) : StickerPosition n → StickerPosition n :=
  g ∘ (quarterTurn move.axis move.layer)^[move.turns.val + 1]

/-- A sticker-position transformation is supercube-solved if it fixes every exterior sticker. -/
def IsSupercubeSolved {n : ℕ} (g : StickerPosition n → StickerPosition n) : Prop :=
  ∀ s : StickerPosition n, IsExterior s → g s = s

/-- Least number of half-turn slice moves restoring all exterior stickers to the identity. -/
noncomputable def supercubeSolveDistance {n : ℕ}
    (g : StickerPosition n → StickerPosition n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), moves.length = d ∧
    IsSupercubeSolved (moves.foldl applyPermMove g)}

/-- Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group in the half-turn
slice metric. -/
noncomputable def supercubeDiameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    supercubeSolveDistance (moves.foldl applyPermMove id) = d}

/-- Least number of quarter-turn slice moves restoring all exterior stickers to the identity. -/
noncomputable def supercubeQTSolveDistance {n : ℕ}
    (g : StickerPosition n → StickerPosition n) : ℕ :=
  sInf {d : ℕ | ∃ moves : List (Move n), (∀ m ∈ moves, m.IsQuarterTurn) ∧
    moves.length = d ∧ IsSupercubeSolved (moves.foldl applyPermMove g)}

/-- Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group in the quarter-turn
slice metric. -/
noncomputable def supercubeQTDiameter (n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ moves : List (Move n),
    supercubeQTSolveDistance (moves.foldl applyPermMove id) = d}

/-- **Exact asymptotic diameter of the `n x n x n` Rubik's cube in the quarter-turn slice metric**
(cf. OEIS A256573): `quarterTurnDiameter n * log n / n^2 -> log(24! / 4!^6) / 4`. -/
theorem quarterTurnDiameter_asymptotic :
    Filter.Tendsto (fun n : ℕ => (quarterTurnDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4)) := by
  sorry

/-- **Exact asymptotic diameter (God's number) of the `n x n x n` Rubik's cube in the half-turn
slice metric** (OEIS A257401, resolving Whitmore's 2021 conjecture and the leading-constant
problem of Demaine, Demaine, Eisenstat, Lubiw, and Winslow, 2011):
`diameter n * log n / n^2 -> log(24! / 4!^6) / 4`. -/
theorem oeis_a257401 :
    Filter.Tendsto (fun n : ℕ => (diameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / (Nat.factorial 4 : ℝ) ^ 6) / 4)) := by
  sorry

/-- **Asymptotic equivalence of the quarter-turn and half-turn slice metrics** on the
`n x n x n` Rubik's cube: `quarterTurnDiameter n / diameter n -> 1` as `n -> ∞`. -/
theorem quarterTurnDiameter_div_diameter_tendsto_one :
    Filter.Tendsto (fun n : ℕ => (quarterTurnDiameter n : ℝ) / (diameter n : ℝ))
      Filter.atTop (nhds 1) := by
  sorry

/-- **Exact asymptotic Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group
(supercube) in the half-turn slice metric**:
`supercubeDiameter n * log n / n^2 -> log(24! / 2) / 4`. -/
theorem supercubeDiameter_asymptotic :
    Filter.Tendsto (fun n : ℕ => (supercubeDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / 2) / 4)) := by
  sorry

/-- **Exact asymptotic Cayley diameter of the `n x n x n` exterior-sticker Rubik's cube group
(supercube) in the quarter-turn slice metric**:
`supercubeQTDiameter n * log n / n^2 -> log(24! / 2) / 4`. -/
theorem supercubeQTDiameter_asymptotic :
    Filter.Tendsto (fun n : ℕ => (supercubeQTDiameter n : ℝ) * Real.log n / (n : ℝ) ^ 2)
      Filter.atTop (nhds (Real.log ((Nat.factorial 24 : ℝ) / 2) / 4)) := by
  sorry

end OeisA257401

end
