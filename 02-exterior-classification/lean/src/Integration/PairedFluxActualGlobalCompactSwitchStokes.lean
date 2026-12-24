import integration_tod3.PairedFluxActualOneChartSwitchStokes
import integration_tod3.SpinActualCompactCollarPartition

/-! The weakly switched current, on the real boundaryless spatial
domain with its original Riemannian density, has zero tested total
divergence. This uses only the ordinary derivative of a smooth
cutoff, never the derivative of the maximum at a tie. -/
namespace EMClassification.Tod3.SwitchedFlux
open Set Filter Function MeasureTheory Tod4 SpinCompactness SpinWeak SpinClifford RestHarmonic
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem ActualWrittenSwitchedField.physical_test_cutoffs_sum_of_germ
    {I : Type*} (W : ActualWrittenSwitchedField A)
    (N : Finset I) (w : I→M→ℝ) (c : M→ℝ) (x : M)
    (ws : ∀ k∈N,restActualSpatialWrittenSmooth A (w k))
    (S : (fun y=>∑ k∈N,w k y)=ᶠ[𝓝 x] c) :
    (∑ k∈N,W.physicalWeightedAt (w k) x)=W.physicalWeightedAt c x := by
  let e := A.chart x
  let z := e x
  let v := actualNativeSwitchVector (W.left x) (W.right x) (W.E x) (W.J x) z
  let p := fun k=>w k ∘ e.symm
  let b := c ∘ e.symm
  have xs := A.memSource x
  have zT := e.map_source xs
  have D : Tendsto e.symm (𝓝 z) (𝓝 x) := by
    have h := (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds zT)).tendsto
    rw [e.left_inv xs] at h
    exact h
  have G : (fun y=>∑ k∈N,p k y)=ᶠ[𝓝 z] b := S.comp_tendsto D
  have ps (k : I) (hk : k∈N) : DifferentiableAt ℝ (p k) z :=
    (((ws k hk x) z zT).contDiffAt (e.open_target.mem_nhds zT)).differentiableAt (by simp)
  have F := (HasFDerivAt.fun_sum (u:=N) (fun k hk=>(ps k hk).hasFDerivAt)).fderiv
  rw [G.fderiv_eq] at F
  have X (i : Ix3) : (∑ k∈N,normCutSpatialPartial (p k) z i)=normCutSpatialPartial b z i := by
    change (∑ k∈N,(fderiv ℝ (p k) z) (endUnitAxis i))=(fderiv ℝ b z) (endUnitAxis i)
    rw [←sum_apply,←F]
  change (∑ k∈N,(w k x*W.readIntrinsic x+dot (normCutSpatialPartial (p k) z) v))=
    c x*W.readIntrinsic x+dot (normCutSpatialPartial b z) v
  rw [Finset.sum_add_distrib,←Finset.sum_mul,S.eq_of_nhds]
  congr 1
  simp only [actual_native_spin_dot_as_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _=>by rw [←Finset.sum_mul,X i])

theorem ActualWrittenSwitchedField.actual_global_physical_compact_switch_test
    [MeasurableSpace M] [BorelSpace M] [Nonempty M] [T2Space M] [SecondCountableTopology M]
    [NormalSpace M] [SigmaCompactSpace M] [LocallyCompactSpace M]
    [ChartedSpace SpaceModel M] [IsManifold CutModel ∞ M]
    (W : ActualWrittenSwitchedField A)
    (compatible : ∀ φ : M→ℝ,ContMDiff CutModel 𝓘(ℝ) ∞ φ → restActualSpatialWrittenSmooth A φ)
    (c : M→ℝ) (cs : restActualSpatialWrittenSmooth A c) (cK : HasCompactSupport c)
    (pos : ∀ p y,y∈(A.chart p).target→∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (A.metric p y) v) :
    Integrable (W.physicalWeightedAt c) A.volume ∧ (∫ x,W.physicalWeightedAt c x ∂A.volume)=0 := by
  let K := tsupport c
  obtain ⟨w,N,C,P⟩ := actual_spatial_collar_compact_neighborhood_partition CutModel cK
    (fun x=> (A.chart x.val).source) (fun x=>(A.chart x.val).open_source)
    (fun x=>A.memSource x.val)
  let v : K→M→ℝ := fun k x=>w k x*c x
  have vs (k : K) (hk : k∈N) : restActualSpatialWrittenSmooth A (v k) :=
    fun p=>(compatible (w k) (C k hk).1 p).mul (cs p)
  have H (k : K) (hk : k∈N) :
      Measurable (W.physicalWeightedAt (v k)) ∧ Integrable (W.physicalWeightedAt (v k)) A.volume ∧
        (∫ x,W.physicalWeightedAt (v k) x ∂A.volume)=0 :=
    W.actual_single_physical_chart_switch_test_integral_zero k.val (v k) (vs k hk)
      ((C k hk).2.1.mul_right) (tsupport_mul_subset_left.trans (C k hk).2.2.1) (pos k.val)
  have S (x : M) : (∑ k∈N,W.physicalWeightedAt (v k) x)=W.physicalWeightedAt c x := by
    by_cases hx : x∈K
    · apply W.physical_test_cutoffs_sum_of_germ N v c x vs
      filter_upwards [P x hx] with y hy
      change (∑ k∈N,w k y*c y)=c y
      rw [←Finset.sum_mul,hy,one_mul]
    · have L (k : K) : W.physicalWeightedAt (v k) x=0 :=
        W.actual_physical_cutoff_off_support (v k) x (fun z=>hx (tsupport_mul_subset_right z))
      simp only [L,Finset.sum_const_zero,W.actual_physical_cutoff_off_support c x hx]
  rw [←funext S]
  refine ⟨integrable_finsetSum _ (fun k hk=>(H k hk).2.1),?_⟩
  rw [integral_finsetSum N (fun k hk=>(H k hk).2.1)]
  exact Finset.sum_eq_zero (fun k hk=>(H k hk).2.2)

#print axioms ActualWrittenSwitchedField.physical_test_cutoffs_sum_of_germ
#print axioms ActualWrittenSwitchedField.actual_global_physical_compact_switch_test
end
end EMClassification.Tod3.SwitchedFlux