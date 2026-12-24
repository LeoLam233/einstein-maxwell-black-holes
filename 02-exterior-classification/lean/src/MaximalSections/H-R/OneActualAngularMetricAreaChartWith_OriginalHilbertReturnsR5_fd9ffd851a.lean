import C30RTod5TheActualAffineUnitSquareWritesExactlyTheSameOriginalAngularAreaDensityR6
import C30RTod5TheLiteralReadBetweenTheOriginalTwoAngularAxesPreservesTheExactRealCoordinateArea
import C30RTod5TheSameMeasuredAngularMetricPaysItsActualWrittenDensityAndFullOpenSupportOnItsOwnCarrierR4
import C30RTod5TheTrueMeasuredUnitSquareSuppliesItsOwnBoundedLocalizationAndReturnInBothPhysicalL2NormsR3

namespace EMClassification.Tod4
open Set Function Filter MeasureTheory Topology
open scoped ENNReal Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)

variable {Y:Type*} [TopologicalSpace Y][MeasurableSpace Y][BorelSpace Y]

/-- The actual measured angular atlas pays the two L² transfers on a
finite-partition square of the same physical chart. The area factor is
precisely the positive affine scale squared times the old physical
density, and both bounded transfers read that very same inverse. -/
theorem c30rTod5_one_measured_angular_chart_and_its_literal_affine_square_pay_both_original_L2_readers_and_its_true_full_density
    (A:ActualOriginalAngleMetricAtlas Y)(μ:Measure Y)
    (actual:∀ i,μ.restrict (A.chart i).source=(A.localMeasure i).restrict (A.chart i).source)
    (i:Y)(e:OpenPartialHomeomorph Y Ω)(a:ℝ)(ap:0<a)
    (source:e.source=(A.chart i).source)
    (box:Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1⊆e.target)
    (same:∀y∈e.source,A.chart i y=
      c30rTod5WriteSameProductAngle
        (c30rTod5ReadSameProductAngle (A.chart i i)+a • (e y-((1/2:ℝ),(1/2:ℝ)))))
    (positive:∀z∈(A.chart i).target,0<A.realDensity i z) :
    let ν:=actualNHScreenSquareMeasure 0 0
    ∃ (q:Y→Ω)(back:Ω→Y) (V:Set Y) (ρ:Ω→ℝ)
      (L:Lp ℝ 2 μ→L[ℝ]Lp ℝ 2 ν) (R:Lp ℝ 2 ν→L[ℝ]Lp ℝ 2 μ),
      Measurable q ∧ Measurable back ∧ MeasurableSet V ∧
      V=e.source∩e ⁻¹' actualNHScreenSquare 0 0 ∧
      (∀y∈e.source,q y=e y) ∧ (∀z∈e.target,back z=e.symm z) ∧
      (∀z,ρ z=a^2*A.realDensity i (c30rTod5WriteSameProductAngle
         (c30rTod5ReadSameProductAngle (A.chart i i)+a • (z-((1/2:ℝ),(1/2:ℝ)))))) ∧
      ContinuousOn ρ (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1) ∧
      (∀z∈Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1,0<ρ z) ∧
      Measure.QuasiMeasurePreserving q (μ.restrict V) ν ∧
      Measure.QuasiMeasurePreserving back ν (μ.restrict V) ∧
      (∀ u,(L u:Ω→ℝ)=ᵐ[ν] fun z=>u (back z)) ∧
      (∀ u,(R u:Y→ℝ)=ᵐ[μ] V.indicator (fun x=>u (q x))) ∧
      Measure.map q (μ.restrict e.source)=
        (((volume:Measure ℝ).prod volume).withDensity (fun z=>ENNReal.ofReal (ρ z))).restrict e.target := by
  classical
  intro ν
  let p:=A.chart i
  let K:=Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1
  let mid:Ω:=((1/2:ℝ),(1/2:ℝ))
  let cent:=c30rTod5ReadSameProductAngle (p i)
  let up(z:Ω):Ω:=cent+a • (z-mid)
  let dn(z:Ω):Ω:=mid+a⁻¹ • (z-cent)
  have uD(z:Ω):up (dn z)=z:=by
    dsimp only [up,dn]
    rw [add_sub_cancel_left,smul_smul,mul_inv_cancel₀ ap.ne',one_smul,add_sub_cancel]
  have dU(z:Ω):dn (up z)=z:=by
    dsimp only [up,dn]
    rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ap.ne',one_smul,add_sub_cancel]
  have ui:Injective up:=LeftInverse.injective dU
  let F:LabelPlane≃ᵐΩ:={
    toEquiv:={
      toFun:=c30rTod5ReadSameProductAngle
      invFun:=c30rTod5WriteSameProductAngle
      left_inv:=c30rTod5_write_read_same_product_angle
      right_inv:=c30rTod5_read_write_same_product_angle }
    measurable_toFun:=c30rTod5ReadSameProductAngle.continuous.measurable
    measurable_invFun:=c30rTod5WriteSameProductAngle.continuous.measurable }
  let val:=fun z:Ω=>c30rTod5WriteSameProductAngle (up z)
  have vi:Injective val:=F.symm.injective.comp ui
  have vt(z:Ω): z∈e.target↔val z∈p.target:=by
    constructor
    · intro Z
      have h:=same (e.symm z) (e.map_target Z)
      change p (e.symm z)=val (e (e.symm z)) at h
      rw [e.right_inv Z] at h
      exact h ▸ p.map_source (source ▸ e.map_target Z)
    · intro Z
      let y:=p.symm (val z)
      have ym:y∈p.source:=p.map_target Z
      have ye:y∈e.source:=source.symm ▸ ym
      have h:val (e y)=val z:=(same y ye).symm.trans (p.right_inv Z)
      exact (vi h) ▸ e.map_source ye
  let q₀:=nullAreaChartExtension p.symm (p i)
  let q:=dn∘F∘q₀
  let back:=nullAreaChartExtension e i
  have qm₀:Measurable q₀:=nullAreaChartExtension_measurable p.symm (p i)
  have dcont:Continuous dn:=by
    dsimp only [dn]
    fun_prop
  have dm:Measurable dn:=dcont.measurable
  have qm:Measurable q:=dm.comp (F.measurable.comp qm₀)
  have bm:Measurable back:=nullAreaChartExtension_measurable e i
  have exactQ(y:Y)(Y₀:y∈e.source):q y=e y:=by
    have eq:q₀ y=p y:=by
      unfold q₀ nullAreaChartExtension
      exact piecewise_eq_of_mem _ _ _ (show y∈(A.chart i).source from source ▸ Y₀)
    change dn (F (q₀ y))=e y
    rw [eq,same y Y₀]
    change dn (F (F.symm (up (e y))))=e y
    rw [F.apply_symm_apply,dU]
  have exactB(z:Ω)(Z:z∈e.target):back z=e.symm z:=by
    unfold back nullAreaChartExtension
    exact piecewise_eq_of_mem _ _ _ Z
  have inv(y:Y)(Y₀:y∈e.source):back (q y)=y:=by
    rw [exactQ y Y₀,exactB _ (e.map_source Y₀),e.left_inv Y₀]
  let vol:Measure Ω:=(volume:Measure ℝ).prod volume
  let u:=fun z:LabelPlane=>ENNReal.ofReal (A.realDensity i z)
  let U:=F.symm ⁻¹' p.target
  have Um:MeasurableSet U:=p.open_target.measurableSet.preimage F.symm.measurable
  have vU:F ⁻¹' U=p.target:=by
    ext z
    change F.symm (F z)∈p.target ↔ z∈p.target
    rw [F.symm_apply_apply]
  have res:(Measure.map F ((volume:Measure LabelPlane).withDensity u)).restrict U=
      Measure.map F (((volume:Measure LabelPlane).withDensity u).restrict p.target):=by
    rw [Measure.restrict_map_of_aemeasurable F.measurable.aemeasurable Um,vU]
  have Fvol:Measure.map F (volume:Measure LabelPlane)=vol:=
    c30rTod5_reading_the_same_two_original_angular_coordinates_preserves_euclidean_area_exactly.map_eq
  have midVol:Measure.map F (((volume:Measure LabelPlane).withDensity u).restrict p.target)=
      (vol.withDensity (fun z=>u (F.symm z))).restrict U:=by
    rw [←res,c30rTod5_true_coordinate_density_follows_its_actual_measurable_equivalence F volume u,Fvol]
  have oldVol:Measure.map q₀ (μ.restrict p.source)=
      ((volume:Measure LabelPlane).withDensity u).restrict p.target:=
    c30rTod5_the_original_angular_metric_measure_has_its_literal_local_written_density A μ actual i
  let ρ:=fun z:Ω=>a^2*A.realDensity i (val z)
  have rt:up ⁻¹' U=e.target:=by
    ext z
    exact (vt z).symm
  have affine:=c30rTod5_an_actual_positive_affine_angular_writing_transports_the_original_area_with_its_exact_square_Jacobian
     vol cent mid a ap (fun z=>A.realDensity i (F.symm z)) U Um
  have read:Measure.map q (μ.restrict e.source)=
      (vol.withDensity (fun z=>ENNReal.ofReal (ρ z))).restrict e.target:=by
    have v:Measure.map dn ((vol.withDensity (fun z=>u (F.symm z))).restrict U)=
        (vol.withDensity (fun z=>ENNReal.ofReal (ρ z))).restrict (up ⁻¹' U):=affine
    change Measure.map (dn∘F∘q₀) (μ.restrict e.source)=_
    rw [source,←Measure.map_map dm (F.measurable.comp qm₀),
      ←Measure.map_map F.measurable qm₀,oldVol,midVol,v,rt]
  have valC:Continuous val:=c30rTod5WriteSameProductAngle.continuous.comp
    (continuous_const.add ((continuous_id.sub continuous_const).const_smul a))
  have ρC:ContinuousOn ρ K:=continuousOn_const.mul
    ((A.densityContinuous i).comp valC.continuousOn (fun z h=>(vt z).1 (box h)))
  have ρ0:∀z∈K,0<ρ z:=fun z Z=>mul_pos (sq_pos_of_pos ap) (positive _ ((vt z).1 (box Z)))
  have jq:actualNHScreenSquare 0 0⊆e.target:=fun z h=>box
    ⟨⟨h.1.1.le,by simpa using h.1.2⟩,⟨h.2.1.le,by simpa using h.2.2⟩⟩
  let V:=e.source∩q ⁻¹' actualNHScreenSquare 0 0
  have Vm:MeasurableSet V:=e.open_source.measurableSet.inter (qm (actualNH_screen_square_measurable 0 0))
  have eqV:V=e.source∩e ⁻¹' actualNHScreenSquare 0 0:=by
    ext y
    change (y∈e.source∧q y∈actualNHScreenSquare 0 0)↔(y∈e.source∧e y∈actualNHScreenSquare 0 0)
    constructor
    · rintro ⟨h,z⟩; exact ⟨h,exactQ y h ▸ z⟩
    · rintro ⟨h,z⟩; exact ⟨h,(exactQ y h).symm ▸ z⟩
  obtain ⟨qp,bp,L,R,lr,rr⟩:=
    c30rTod5_the_true_measured_unit_square_gives_both_quasipreserving_readers_and_both_native_L2_linear_maps
      μ e.source e.open_source.measurableSet q qm back bm inv e.target e.open_target.measurableSet ρ ρC ρ0 jq read
  exact ⟨q,back,V,ρ,L,R,qm,bm,Vm,eqV,exactQ,exactB,fun _=>rfl,ρC,ρ0,qp,bp,lr,rr,read⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_one_measured_angular_chart_and_its_literal_affine_square_pay_both_original_L2_readers_and_its_true_full_density