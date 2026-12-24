import integration_tod3.RecoveryActualMatchingMPChartReadsTrueRawHarmonicDevelopedOrbit

/-! The only input used for integrating the true stationary flow is
the time column of the arbitrary original chart. This general form
applies to KN as well as MP, with no static metric assumption. -/
namespace EMClassification.ConverseGlue
open Set Filter Function Topology
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1750000
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem actual_any_genuine_four_chart_with_normalized_time_column_conjugates_the_whole_original_stationary_flow
    (H : ClassificationInput (M:=M) (S:=S)) (U:Set SpaceTimeModel) (α:ℝ) (α0:α≠0)
    (C:ChartDiffeo H.outside U)
    (axis:∀x∈H.outside,mfderiv STModel STModel C.toFun x (α • H.T x)=eAxis 0)
    (x : M) (hx : x∈H.outside) (t : ℝ) :
    C.toFun (H.flow.eval t x)=C.toFun x+(t/α) • eAxis 0 := by
  let c : ℝ→M := fun s=>H.flow.eval s x
  let g := C.toFun ∘ c
  let v : SpaceTimeModel := α⁻¹ • eAxis 0
  let f : ℝ→SpaceTimeModel := fun s=>g s-s • v
  have ins (s : ℝ) : c s∈H.outside := (stationaryRestriction H.flow H.outside H.outside_stationary s ⟨x,hx⟩).property
  have d (s : ℝ) : HasDerivAt f 0 s := by
    let J := mfderiv STModel STModel C.toFun (c s)
    have dC : MDifferentiableAt STModel STModel C.toFun (c s) :=
      ((C.smooth _ (ins s)).contMDiffAt (H.actualOutside_isOpen.mem_nhds (ins s))).mdifferentiableAt (by simp)
    have dc : MDifferentiableAt RModel STModel c s := (H.complete_generator x).1.contMDiffAt.mdifferentiableAt (by simp)
    have gd : DifferentiableAt ℝ g s := (dC.comp s dc).differentiableAt
    have j : fderiv ℝ g s 1=J (H.T (c s)) := by
      change fderiv ℝ (C.toFun∘c) s 1=_
      rw [←mfderiv_eq_fderiv,mfderiv_comp s dC dc]
      change J (velocity c s)=J (H.T (c s))
      rw [(H.complete_generator x).2 s]
    let w : SpaceTimeModel := J (H.T (c s))
    have wr : (α • w : SpaceTimeModel)=eAxis 0 := (J.map_smul α (H.T (c s))).symm.trans (axis (c s) (ins s))
    have v₁ : w=v := by
      unfold v
      rw [←wr,smul_smul,inv_mul_cancel₀ α0,one_smul]
    have g₁ := gd.hasFDerivAt.hasDerivAt
    change HasDerivAt g (fderiv ℝ g s 1) s at g₁
    have g₂ : HasDerivAt g v s := (j.trans v₁) ▸ g₁
    have k₁ : HasDerivAt (fun a:ℝ=>a • v) v s := by simpa only [id_eq,one_smul] using (hasDerivAt_id s).smul_const v
    have H' := g₂.sub k₁
    change HasDerivAt f (v-v) s at H'
    rwa [sub_self] at H'
  have eq : f t=f 0 := isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
    (fun s _=>(d s).differentiableAt.differentiableWithinAt) (fun s _=>(d s).deriv) (mem_univ t) (mem_univ 0)
  change g t-t • v=C.toFun (H.flow.eval 0 x)-(0:ℝ) • v at eq
  rw [H.flow.zero,zero_smul,sub_zero] at eq
  change g t=C.toFun x+(t/α) • eAxis 0
  calc
    _=(g t-t • v)+t • v := by abel
    _=C.toFun x+(t/α) • eAxis 0 := by rw [eq];simp only [v,smul_smul,div_eq_mul_inv]

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_any_genuine_four_chart_with_normalized_time_column_conjugates_the_whole_original_stationary_flow
