import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147778

open PEqualNP.CircuitLowerBounds

def circ : Circuit := ⟨[⟨GateOp.and, [1, 3]⟩, ⟨GateOp.not, [6]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.or, [9, 8]⟩, ⟨GateOp.or, [10, 7]⟩], 11⟩

theorem fan : PEqualNP.MetaComplexity.FanInTwo circ := by
  intro g hg
  simp only [circ, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147778

theorem PEqualNP.Outside.L_meta_147778 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158509296088724479 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨PEqualNP.Outside.L_meta_147778.circ, PEqualNP.Outside.L_meta_147778.fan, ?_⟩
  decide
