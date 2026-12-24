import C30RSeatEndsZeroCutMaterialExponential
import C30RSeatEndsAffineUniqueness
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- The actual light ray is linearly independent of the two genuine section
columns because no nonzero vector in their positive screen can be null.
This does not require asserting that the reference section is invariant. -/
theorem strict_positivity_of_the_original_section_metric_and_the_actual_nonzero_light_tangent_give_full_material_rank_at_the_zero_affine_cut
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (H:ClassificationInput (M:=M) (S:=S))(p:M)(L:E→M×SpaceTimeModel)(a:E)
    (inside:∀ᶠ y in 𝓝 a,(L y).1∈(extChartAt STModel p).source)
    (sm:ContDiffAt ℝ ∞ (fun y=>phaseIn p (L y)) a)
    (att:∀ᶠ w:ℝ×E in 𝓝 (0,a),w.1∈H.originalCenteredAffineDomain (L w.2))
    (sq:ContMDiffAt 𝓘(ℝ,E) STModel ∞ (fun y=>(L y).1) a)
    (positive:∀v:E,v≠0→let d:=mfderiv 𝓘(ℝ,E) STModel (fun y=>(L y).1) a v; 0<H.g (L a).1 d d)
    (null:H.g (L a).1 (L a).2 (L a).2=0)(nonzero:(L a).2≠0):
    let J:=fun w:ℝ×E=>(H.originalCenteredAffinePhase (L w.2) w.1).1
    ContMDiffAt 𝓘(ℝ,ℝ×E) STModel ∞ J (0,a) ∧
      Injective (mfderiv 𝓘(ℝ,ℝ×E) STModel J (0,a)):=by
  intro J
  let q:=fun y:E=>(L y).1
  let chart:=extChartAt STModel p;let I:=𝓘(ℝ,E);let K:=𝓘(ℝ,ℝ×E)
  let T:E→L[ℝ]TVec (q a):=mfderiv I STModel q a;let k:TVec (q a):=(L a).2
  have src:q a∈chart.source:=inside.self_of_nhds
  have eq0:J (0,a)=q a:=congrArg Prod.fst (true_zero_read H (L a)).2
  have cs:ContMDiffAt STModel STModel ∞ chart (q a):=contMDiffAt_extChartAt' (by simpa only [chart,extChartAt_source] using src)
  have m:=cs.mdifferentiableAt (by decide)
  obtain ⟨reg,cols⟩:=the_actual_material_null_sheet_event_is_smooth_at_its_original_zero_cut_with_the_true_section_columns_and_the_original_normalized_light_velocity_as_its_radial_column H p L a inside sm att
  have chain(v:E):fderiv ℝ (fun y=>chart (L y).1) a v=chartForward p (q a) (T v):=by
    change fderiv ℝ (chart ∘ q) a v=_
    rw [←mfderiv_eq_fderiv]
    exact mfderiv_comp_apply a m (sq.mdifferentiableAt (by decide)) v
  have wr(v:ℝ×E):fderiv ℝ (chart∘J) (0,a) v=chartForward p (q a) (T v.2+v.1 • k):=by
    rw [cols,chain,map_add,map_smul]
  have inj:Injective (fderiv ℝ (chart∘J) (0,a)):=by
    apply (injective_iff_map_eq_zero (fderiv ℝ (chart∘J) (0,a)).toLinearMap).mpr
    rintro ⟨r,w⟩ h
    have hw:chartForward p (q a) (T w+r • k)=0:=(wr (r,w)).symm.trans h
    have hb:=congrArg (chartBackward p (q a)) hw
    rw [chartBackward_forward p _ src,map_zero] at hb
    have v:T w= -(r • k):=eq_neg_of_add_eq_zero_left hb
    have hk:H.g (q a) k k=0:=null
    have vv0:H.g (q a) (r • k) (r • k)=0:=by
      rw [(H.g (q a)).map_smul r k]
      change r • ((H.g (q a)) k (r • k))=0
      rw [(H.g (q a) k).map_smul r k,hk,smul_zero,smul_zero]
    have vv:H.g (q a) (T w) (T w)=0:=by
      rw [v,(H.g (q a)).map_neg]
      change -(H.g (q a) (r • k) (-(r • k)))=0
      rw [(H.g (q a) (r • k)).map_neg,neg_neg,vv0]
    have wz:w=0:=by by_contra nw;exact (ne_of_gt (positive w nw)) vv
    have tz:T 0=0:=T.map_zero
    have wz':T w=0:=(congrArg T wz).trans tz
    have rz:r • k=0:=(zero_add _).symm.trans ((congrArg (fun z:TVec (q a)=>z+r • k) wz').symm.trans hb)
    exact Prod.ext ((smul_eq_zero.mp rz).resolve_right nonzero) wz
  have atJ:MDifferentiableAt STModel STModel chart (J (0,a)):=eq0.symm ▸ m
  refine ⟨reg,?_⟩
  intro u v uv
  apply inj
  rw [←mfderiv_eq_fderiv,mfderiv_comp (I:=K) (0,a) atJ (reg.mdifferentiableAt (by decide))]
  exact congrArg (mfderiv STModel STModel chart (J (0,a))) uv
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.strict_positivity_of_the_original_section_metric_and_the_actual_nonzero_light_tangent_give_full_material_rank_at_the_zero_affine_cut
