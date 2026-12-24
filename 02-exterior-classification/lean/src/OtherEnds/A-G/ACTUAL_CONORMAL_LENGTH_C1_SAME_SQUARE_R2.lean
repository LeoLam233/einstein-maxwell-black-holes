import TOD6_OTHER_END_ACTUAL_SAME_RAISED_CONORMAL_C1_R5
open Set Filter
open scoped Topology ContDiff BigOperators Matrix
namespace EMClassification
noncomputable section

theorem other_end_actual_conormal_length_C1_same_square
    (I : SpaceModel → Matrix Ix3 Ix3 ℝ) (f : SpaceModel → ℝ) (x : SpaceModel)
    (hI : ∀ i j, ContDiffAt ℝ 1 (fun y => I y i j) x) (hF : ContDiffAt ℝ 2 f x)
    (hQ : 0 < ∑ i : Ix3, fderiv ℝ f x (endUnitAxis i) *
      ∑ j : Ix3, I x i j * fderiv ℝ f x (endUnitAxis j)) :
    ContDiffAt ℝ 1 (otherEndWrittenConormalLength I f) x := by
  classical
  let d := fun j : Ix3 => fun y => fderiv ℝ f y (endUnitAxis j)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) x := hF.fderiv_right (m:=1) (by decide)
  have hd (j : Ix3) : ContDiffAt ℝ 1 (d j) x := hD.clm_apply contDiffAt_const
  have hSum (J : Finset Ix3) (b : Ix3 → SpaceModel → ℝ)
      (hb : ∀ i, ContDiffAt ℝ 1 (b i) x) :
      ContDiffAt ℝ 1 (fun y => ∑ i ∈ J, b i y) x := by
    induction J using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using
        (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : SpaceModel => (0:ℝ)) x)
    | @insert i S hi hS =>
        simpa only [Finset.sum_insert hi] using (hb i).add hS
  have hM : ContDiffAt ℝ 1 (fun y => ∑ i : Ix3, d i y * ∑ j : Ix3, I y i j * d j y) x :=
    hSum Finset.univ _ (fun i => (hd i).mul (hSum Finset.univ _ (fun j => (hI i j).mul (hd j))))
  have hRead : otherEndWrittenConormalLength I f =
      (fun y => Real.sqrt (∑ i : Ix3, d i y * ∑ j : Ix3, I y i j * d j y)) :=
    funext (other_end_actual_conormal_length_same_three_slots I f)
  rw [hRead]
  exact hM.sqrt hQ.ne'

end
end EMClassification
#print axioms EMClassification.other_end_actual_conormal_length_C1_same_square
