import C30RSeatEndsEveryActualInteriorEventOfTheSameADMElectrovacExteriorReadsItsOwnElectricMagneticAndCorrectedTwistPotentialsSmoothlyAndEveryPositiveMaterialAnchorInheritsTheSameThreeReadingsR2
import C30RSeatEndsTheSameSmoothSignedNativeWriterPullsBackTheGenuineOriginalKillingMaxwellAndKomarRadialRowsWithOnePhysicalOrientationOnItsTruePositivePart
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Tod4 Tod3.RestHarmonic
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
/-- The same genuine spacetime prism pays the three potentials of its original
physical ADM receipt across its zero face. The local spacetime chart need not
be the material chart and is not required to have the same orientation. -/
theorem every_genuine_signed_original_material_prism_extends_the_three_actual_ernst_potentials_of_its_same_physical_ADM_receipt_without_radial_data_or_additive_constants
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    {Z:Type}[NormedAddCommGroup Z][NormedSpace ℝ Z][ProperSpace Z]
    (J:ℝ×Z→M)(O:Set Z)(Oo:IsOpen O)(conn:IsPreconnected O)(z₀:Z)(hz:z₀∈O)
    (w:ℝ)(wp:0<w)(p:M)
    (js:ContMDiffOn 𝓘(ℝ,ℝ×Z) STModel ∞ J (Ioo (-w) w×ˢO))
    (inside:MapsTo J (Ioo (-w) w×ˢO) (extChartAt STModel p).source)
    (positive:MapsTo J (Ioo (0:ℝ) w×ˢO) H.outside):
    ∃ A B Ψ:ℝ×Z→ℝ,
      ContDiffOn ℝ ∞ A (Ioo (-w) w×ˢO) ∧ ContDiffOn ℝ ∞ B (Ioo (-w) w×ˢO) ∧
      ContDiffOn ℝ ∞ Ψ (Ioo (-w) w×ˢO) ∧
      EqOn A (D.electric∘J) (Ioo (0:ℝ) w×ˢO) ∧ EqOn B (D.magnetic∘J) (Ioo (0:ℝ) w×ˢO) ∧
      EqOn Ψ (D.twist∘J) (Ioo (0:ℝ) w×ˢO):=by
  let V:=Ioo (-w) w×ˢO
  let U:=Ioo (0:ℝ) w×ˢO
  let χ:=extChartAt STModel p
  let f:=χ∘J
  let L:=χ.symm∘f
  let r₀:=w/2
  have rp:0<r₀:=half_pos wp
  have rw:r₀<w:=half_lt_self wp
  have vo:IsOpen V:=isOpen_Ioo.prod Oo
  have sub:U⊆V:=fun x h=>⟨⟨lt_trans (neg_lt_zero.mpr wp) h.1.1,h.1.2⟩,h.2⟩
  have eq:EqOn L J V:=fun _ h=>χ.left_inv (inside h)
  have native:ContMDiffOn STModel STModel ∞ χ χ.source:=by
    simpa only [χ,extChartAt_source] using (contMDiffOn_extChartAt : ContMDiffOn STModel STModel ∞ (extChartAt STModel p) (chartAt SpaceTimeModel p).source)
  have fs:ContDiffOn ℝ ∞ f V:=contMDiffOn_iff_contDiffOn.mp (native.comp js inside)
  have fg:MapsTo f V χ.target:=fun _ h=>χ.map_source (inside h)
  have ls:ContMDiffOn 𝓘(ℝ,ℝ×Z) STModel ∞ L V:=(contMDiffOn_extChartAt_symm (I:=STModel) (n:=∞) p).comp (contMDiffOn_iff_contDiffOn.mpr fs) fg
  have lp:MapsTo L U H.outside:=fun x h=>(eq (sub h)).symm ▸ positive h
  obtain ⟨σ,a,b,v,_,_,as_,bs_,vs_,rows⟩:=
    the_signed_native_material_receiving_chart_itself_pays_the_three_original_ernst_radial_rows_with_the_same_stationary_generator_and_true_positive_side_orientation
      H D p f V U vo sub (isPreconnected_Ioo.prod conn) (r₀,z₀) ⟨⟨rp,rw⟩,hz⟩ fs fg (fun _ h=>lp h)
      (fun _=>(1,0)) contDiffOn_const
  have ins:MapsTo (fun z:Z=>(r₀,z)) O U:=fun z h=>⟨⟨rp,rw⟩,h⟩
  have data:=every_genuine_smooth_positive_material_anchor_keeps_all_three_actual_ADM_ernst_potentials_smooth H D
    (fun z:Z=>L (r₀,z)) O (fun z h=>lp (ins h)) (ls.comp (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_const.prodMk contDiffOn_id)) (fun z h=>sub (ins h)))
  obtain ⟨A,B,C,sa,sb,sc,ea,eb,ec⟩:=
    c30rTod5_the_raw_radial_readings_of_the_same_original_fields_pay_the_signed_extension_of_its_literal_ADM_receipt_potentials
      D L O Oo w r₀ rp rw (fun _ h=>lp h)
      (fun _ h=>(ls.contMDiffAt (vo.mem_nhds (sub h))).mdifferentiableAt (by simp))
      data.1 data.2.1 data.2.2 a b v as_ bs_ vs_ (fun x h=>(rows x h).1) (fun x h=>(rows x h).2.1) (fun x h=>(rows x h).2.2)
  exact ⟨A,B,C,sa,sb,sc,fun x h=>(ea h).trans (congrArg D.electric (eq (sub h))),
    fun x h=>(eb h).trans (congrArg D.magnetic (eq (sub h))),fun x h=>(ec h).trans (congrArg D.twist (eq (sub h)))⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.every_genuine_signed_original_material_prism_extends_the_three_actual_ernst_potentials_of_its_same_physical_ADM_receipt_without_radial_data_or_additive_constants
