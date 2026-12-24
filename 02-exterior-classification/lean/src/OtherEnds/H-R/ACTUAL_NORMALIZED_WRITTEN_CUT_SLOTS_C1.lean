import TOD6_OTHER_END_ACTUAL_WRITTEN_NORMALIZED_PAIRING
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Set Filter Function Matrix
open scoped Topology ContDiff Matrix BigOperators
namespace EMClassification
noncomputable section

/-- Each component of the exact inward unit normal admits a real C¹
extension through a smooth continuation, on the same cut, whenever the
squared spatial raised norm is strictly positive. -/
theorem other_end_actual_written_normalized_cut_slots_C1
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ) (x : SpaceModel)
    (hI : ∀ i j, ContDiffAt ℝ 1 (fun y => I y i j) x)
    (hF : ContDiffAt ℝ 2 f x)
    (hQ : 0 < ∑ i : Ix3, fderiv ℝ f x (endUnitAxis i) *
      ∑ j : Ix3, I x i j * fderiv ℝ f x (endUnitAxis j)) (i : Ix3) :
    ContDiffAt ℝ 1 (fun y =>
        (∑ j : Ix3, I y i j * fderiv ℝ f y (endUnitAxis j)) /
        Real.sqrt (∑ k : Ix3, fderiv ℝ f y (endUnitAxis k) *
          ∑ j : Ix3, I y k j * fderiv ℝ f y (endUnitAxis j))) x := by
  classical
  let d := fun j : Ix3 => fun y => fderiv ℝ f y (endUnitAxis j)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) x := hF.fderiv_right (m:=1) (by decide)
  have hd (j : Ix3) : ContDiffAt ℝ 1 (d j) x := hD.clm_apply contDiffAt_const
  have hSum (J : Finset Ix3) (b : Ix3 → SpaceModel → ℝ)
      (hb : ∀ i, ContDiffAt ℝ 1 (b i) x) :
      ContDiffAt ℝ 1 (fun y => ∑ i ∈ J, b i y) x := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (contDiffAt_const (c:= (0:ℝ)) : ContDiffAt ℝ 1 (fun _ : SpaceModel => (0:ℝ)) x)
    | @insert i S hi hS =>
      simpa only [Finset.sum_insert hi] using (hb i).add hS
  have hM : ContDiffAt ℝ 1 (fun y => ∑ i : Ix3, d i y * ∑ j : Ix3, I y i j * d j y) x :=
    hSum Finset.univ _ (fun i => (hd i).mul (hSum Finset.univ _ (fun j => (hI i j).mul (hd j))))
  have hZ : ContDiffAt ℝ 1 (fun y => ∑ j : Ix3, I y i j * d j y) x :=
    hSum Finset.univ _ (fun j => (hI i j).mul (hd j))
  exact hZ.div (hM.sqrt hQ.ne') (Real.sqrt_pos.2 hQ).ne'

end
end EMClassification
#print axioms EMClassification.other_end_actual_written_normalized_cut_slots_C1