import TOD6_HORIZON_ACTUAL_AUXILIARY_OBSERVER_FORM_R3

open Set Filter Function
open scoped Topology ContDiff BigOperators
namespace EMClassification
noncomputable section

private theorem observer_Cinf_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : SpaceTimeModel} (T : Finset Ix4) (f : Ix4 → SpaceTimeModel → F)
    (hf : ∀ i ∈ T, ContDiffAt ℝ ∞ (f i) x) :
    ContDiffAt ℝ ∞ (fun x => ∑ i ∈ T, f i x) x := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (contDiffAt_const (c := (0:F)))
  | insert a K ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem observer_Cinf_factor {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : SpaceTimeModel} {f : SpaceTimeModel → ℝ} (h : ContDiffAt ℝ ∞ f x) (a : F) :
    ContDiffAt ℝ ∞ (fun y => f y • a) x := h.smul contDiffAt_const

theorem horizon_auxiliary_observer_form_smooth_at
    (B : SpaceTimeModel → ChartBilinear) (V : SpaceTimeModel → SpaceTimeModel)
    (x : SpaceTimeModel)
    (hB : ContDiffAt ℝ ∞ B x) (hV : ContDiffAt ℝ ∞ V x)
    (hN : B x (V x) (V x) ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => horizon_auxiliary_observer_form (B y) (V y)) x := by
  let A := fun y => horizon_auxiliary_observer_form (B y) (V y)
  let G : Cov2 := fun y i j => A y (eAxis i) (eAxis j)
  have hA (i j : Ix4) : ContDiffAt ℝ ∞ (fun y => G y i j) x := by
    simp only [G,A,horizon_auxiliary_observer_form_apply]
    have hObs := hB.clm_apply hV
    have hVV := hObs.clm_apply hV
    have hScale := (contDiffAt_const (c:=(2:ℝ))).div hVV hN
    exact ((hB.clm_apply (contDiffAt_const (c:=eAxis i))).clm_apply (contDiffAt_const (c:=eAxis j))).sub
      ((hScale.mul (hObs.clm_apply (contDiffAt_const (c:=eAxis i)))).mul
        (hObs.clm_apply (contDiffAt_const (c:=eAxis j))))
  have hChart : ContDiffAt ℝ ∞ (chartB G) x := by
    unfold chartB
    apply observer_Cinf_sum
    intro i _
    apply observer_Cinf_sum
    intro j _
    exact observer_Cinf_factor (hA i j) _
  have he : A = chartB G := by
    funext y
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    rw [chartB_eval]
    conv_lhs => rw [← sum_smul_eAxis u,← sum_smul_eAxis v]
    simp only [map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,Finset.mul_sum,G]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change ContDiffAt ℝ ∞ A x
  rwa [he]

end
end EMClassification
#print axioms EMClassification.horizon_auxiliary_observer_form_smooth_at
