import integration_tod3.SpinActualNativeOpenParallelFlatness
import integration_tod3.RecoveryActualParallelSpinNormalize
import integration_tod3.RecoveryActualFlatChartFromSameParallelSpin

/-! Retain, rather than discard, the actual equality spinor.
Its explicit half-conformal scaling and pointwise normalization
are on the same genuine physical chart. The auxiliary extension
used to differentiate a germ changes no native field or topology. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 17000000

theorem actual_native_spin_cov_on_same_metric_germ
    {h g : SpatialCov2} {x : SpaceModel} (hg : h=ᶠ[𝓝 x]g)
    (z : SpaceModel→Spin) (i : Ix3) :
    actualNativeSpinCov h i z x=actualNativeSpinCov g i z x := by
  unfold actualNativeSpinCov actualNativeSpinFrameGamma actualNativeSpinConnection
  rw [hg.self_of_nhds,actual_native_spin_Gamma_metric_germ hg i,
    actual_native_spin_PartialMatrix_germ (hg.mono fun y hy=>congrArg actualSpinCoframe hy) i]

theorem actual_native_local_half_conformal_reads_same_improved_connection
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x : SpaceModel) (hx : x∈Ω) (ud : DifferentiableAt ℝ u x)
    (q : SpaceModel→Spin) (qd : ∀ a,DifferentiableAt ℝ (fun y=>q y a) x) (i : Ix3) :
    actualNativeSpinCov (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i
      (actualNativeSpinHalfConformal u q) x=
      (Real.exp (-u x/2):ℂ) • actualNativeSpinImprovedCov h u i q x := by
  obtain ⟨χ,C,_cmp,cs,cb,one⟩ := actual_native_compact_spatial_plateau (K:={x}) (Ω:=Ω)
    isCompact_singleton O (singleton_subset_iff.mpr hx)
  let g := actualNativeSpatialExtendMetric χ h
  obtain ⟨gs,gg,gp⟩ := actual_native_cutoff_metric_extension O χ h C cs cb H S P
  have cut : χ=ᶠ[𝓝 x](fun _=>1) := by simpa only [nhdsSet_singleton] using one
  have hg : h=ᶠ[𝓝 x]g := cut.mono fun y hy=>by simp [g,actualNativeSpatialExtendMetric,hy]
  have e : nativeSpinConformalMetric h (fun y=>Real.exp (u y))=ᶠ[𝓝 x]
      nativeSpinConformalMetric g (fun y=>Real.exp (u y)) :=
    hg.mono fun y hy=>by simp only [nativeSpinConformalMetric,hy]
  rw [actual_native_spin_cov_on_same_metric_germ e,
    actual_native_half_conformal_improved_connection g u gs gg gp x ud i q qd,
    ←actual_native_improved_connection_same_three_germs hg Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl i]

theorem actual_recovery_unit_parallel_conformal_spin_from_same_original_limit
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (u : SpaceModel→ℝ) (q : SpaceModel→Spin)
    (H : ∀ a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U : ContDiffOn ℝ ∞ u Ω)
    (S : ∀ y∈Ω,∀ a b,h y a b=h y b a)
    (P : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (Q : ∀ a,ContDiffOn ℝ ∞ (fun y=>q y a) Ω)
    (q0 : ∀ y∈Ω,0<sqSpin (q y))
    (par : ∀ y∈Ω,∀ i,actualNativeSpinImprovedCov h u i q y=0) :
    let e := actualNativeNormalizeSpinor (actualNativeSpinHalfConformal u q)
    let g := nativeSpinConformalMetric h (fun y=>Real.exp (u y))
    (∀ a,ContDiffOn ℝ ∞ (fun y=>e y a) Ω) ∧
      ∀ y∈Ω,sqSpin (e y)=1 ∧ ∀ i,actualNativeSpinCov g i e y=0 := by
  intro e g
  let v := actualNativeSpinHalfConformal u q
  have vs (a : Fin 2) : ContDiffOn ℝ ∞ (fun y=>v y a) Ω := by
    change ContDiffOn ℝ ∞ (fun y=>(Real.exp (-u y/2):ℂ)*q y a) Ω
    have E : ContDiffOn ℝ ∞ (fun y=>Real.exp (-u y/2)) Ω :=
      Real.contDiff_exp.comp_contDiffOn (U.neg.div_const _)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn E).mul (Q a)
  have V0 (y : SpaceModel) (hy : y∈Ω) : 0<sqSpin (v y) := by
    unfold v actualNativeSpinHalfConformal
    rw [actual_native_real_smul_spin_square]
    exact mul_pos (sq_pos_of_pos (Real.exp_pos _)) (q0 y hy)
  have vp (y : SpaceModel) (hy : y∈Ω) (i : Ix3) : actualNativeSpinCov g i v y=0 := by
    change actualNativeSpinCov (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i
      (actualNativeSpinHalfConformal u q) y=0
    rw [actual_native_local_half_conformal_reads_same_improved_connection Ω O h u H S P y hy
      ((U.contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)) q
      (fun a=>((Q a).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)) i,par y hy i,smul_zero]
  refine ⟨fun a=>actual_native_normalized_spin_smooth Ω v vs V0 a,?_⟩
  intro y hy
  exact ⟨actual_native_normalized_spin_unit v y (V0 y hy),
    fun i=>actual_native_normalized_parallel_spin g v y
      (fun a=>((vs a).contDiffAt (O.mem_nhds hy)).differentiableAt (by simp)) (vp y hy) (V0 y hy) i⟩

#print axioms actual_native_spin_cov_on_same_metric_germ
#print axioms actual_native_local_half_conformal_reads_same_improved_connection
#print axioms actual_recovery_unit_parallel_conformal_spin_from_same_original_limit
end
end EMClassification.Tod3.Recovery