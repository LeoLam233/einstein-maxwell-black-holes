import C30RSeatSpin.OriginalCountedPureEndBookOwnsStaticOpticalLimitsFromItsSameMaterialReference
import C30RSeatSpin.TwoPhysicalMaterialReferencesOfOneMarkHaveTheSameTrueEndR2

/-! The ordinary static optical construction can use its own actual
material exponential. It controls every other genuine counting reference
attached to the identical separated original mark by inclusion of their
deep physical orbit sets. There is no equality of radial coordinates and
no assumed coincidence of independently chosen transports. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric Topology Tod4 RestHarmonic SpinClifford PairedGeometry
open C30RSeatEnds ChartCovariance
open scoped Topology Manifold ContDiff Matrix
noncomputable section
set_option autoImplicit false

variable {M S:Type*}
  [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem kn_actual_every_counting_reference_of_the_same_original_pure_mark_inherits_uniform_static_development_and_lapse_limits_without_a_common_radial_gauge
    {H:ClassificationInput (M:=M) (S:=S)} {R:OriginalC30RSignedDegreeSection H}
    {c:edgeComponents R.sectionSet} (up:Bool)
    (one:∀l∈c.val,l.val.point∈(if up then H.Hplus else H.Hminus))
    (D:PhysicalReferenceForOneOriginalMark R c) :
    let Q:=OrbitSpace H.flow H.outside
    letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
    ∀ {τ:ℝ} (A:RestActualOriginalPhysicalEndReceipt H τ) (σ:Q→H.actualOutsideOpen)
      (C:ActualSpatialMetricAtlas Q) (u:Q→ℝ) (F:MetricField M),
      (∀z,actualRecoveryPremodelOriginalPhysicalTensorPair H A σ C u F z) →
      ∀ (Y:Q→SpaceModel),
      (∀q y,y∈(C.chart q).target→ContDiffAt ℝ ∞ (Y∘(C.chart q).symm) y ∧
        (actualNativeSpatialJacobian (Y∘(C.chart q).symm) y).transpose*
         actualNativeSpatialJacobian (Y∘(C.chart q).symm) y=
           Real.exp (u ((C.chart q).symm y))^2 • C.metric q y) →
      ContMDiff CutModel STModel ∞ σ →
      (∀q,ContMDiffAt CutModel NativeSpaceModel ∞ (C.chart q) q) →
      ∃ p:SpaceModel,
        (∀U:Set SpaceModel,U∈𝓝 p→∃r>0,∀x:↥(Ioo (0:ℝ) D.a)×↥c.val,x.1.val<r→Y (D.b x)∈U) ∧
        (∀ε>0,∃r>0,∀x:↥(Ioo (0:ℝ) D.a)×↥c.val,x.1.val<r→Real.exp (u (D.b x))<ε) := by
  intro Q
  letI:ChartedSpace SpaceModel Q:=H.actualOrbitChartedSpace
  intro τ A σ C u F physical Y Yg σs Cs
  obtain ⟨E,_,_,opt⟩:=
    kn_actual_the_same_pure_counting_packet_from_the_original_section_owns_its_static_development_and_lapse_rates_on_every_real_deep_material_ray R c up one
  obtain ⟨p,T,_,B,_,L,_,bounds⟩:=opt A σ C u F physical Y Yg σs Cs
  have transfer :=
    (two_actual_zero_time_references_with_the_same_separated_original_mark_have_identical_deep_end_filters_before_any_global_count D E).1
  have read (a:ℝ) (ha:T≤a) :
      ∃ r>0,∀ x:↥(Ioo (0:ℝ) D.a)×↥c.val,x.1.val<r→
        ∃ s≥a,‖Y (D.b x)-p‖≤B*Real.exp (-(1/2:ℝ)*s) ∧
          Real.exp (u (D.b x))≤L*Real.exp (-(1/2:ℝ)*s) := by
    obtain ⟨r,rp,inside⟩:=transfer (Real.exp (-a)) (Real.exp_pos _)
    refine ⟨r,rp,fun x xr=>?_⟩
    obtain ⟨y,yr,eq⟩:=inside ⟨x,xr,rfl⟩
    let s := -Real.log y.1.val
    have sa:a≤s := by
      have hi := (Real.log_lt_iff_lt_exp y.1.property.1).mpr (show y.1.val<Real.exp (-a) from yr)
      dsimp [s]
      linarith only [hi]
    obtain ⟨v,ev,b,l⟩:=bounds s (ha.trans sa) y.2
    have same:v=y.1 := by
      apply Subtype.ext
      simpa [s,Real.exp_log y.1.property.1] using ev
    rw [same] at b l
    exact ⟨s,sa,by rw [←eq];exact b,by rw [←eq];exact l⟩
  have vanish (A ε:ℝ) (ep:0<ε) : ∃ a,∀ s≥a,A*Real.exp (-(1/2:ℝ)*s)<ε := by
    have ht:Tendsto (fun s:ℝ=>(1/2:ℝ)*s) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
    have hd:Tendsto (fun s:ℝ=>A*Real.exp (-(1/2:ℝ)*s)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,neg_mul,mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul A
    exact eventually_atTop.mp (hd.eventually (Iio_mem_nhds ep))
  refine ⟨p,?_,?_⟩
  · intro U hU
    obtain ⟨ε,ep,ball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨a,done⟩ := vanish B ε ep
    obtain ⟨r,rp,check⟩:=read (max T a) (le_max_left _ _)
    refine ⟨r,rp,fun x xr=>ball ?_⟩
    obtain ⟨s,sa,b,_⟩:=check x xr
    rw [Metric.mem_ball,dist_eq_norm]
    exact b.trans_lt (done s ((le_max_right _ _).trans sa))
  · intro ε ep
    obtain ⟨a,done⟩ := vanish L ε ep
    obtain ⟨r,rp,check⟩:=read (max T a) (le_max_left _ _)
    refine ⟨r,rp,fun x xr=>?_⟩
    obtain ⟨s,sa,_,b⟩:=check x xr
    exact b.trans_lt (done s ((le_max_right _ _).trans sa))

end
end EMClassification.Tod3.Recovery

#print axioms EMClassification.Tod3.Recovery.kn_actual_every_counting_reference_of_the_same_original_pure_mark_inherits_uniform_static_development_and_lapse_limits_without_a_common_radial_gauge
