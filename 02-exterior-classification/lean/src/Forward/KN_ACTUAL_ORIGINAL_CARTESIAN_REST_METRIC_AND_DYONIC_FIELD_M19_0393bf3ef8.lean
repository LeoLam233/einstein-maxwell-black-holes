import TOD2_FORWARD_KN_ACTUAL_PUBLIC_AND_NATIVE_CARTESIAN_CHARTS_OF_THE_VERY_SAME_ORIGINAL_EXTERIOR_M18
import TOD2_FORWARD_KN_ACTUAL_PUBLIC_FIVE_SLOTS_SEPARATE_ALL_TRUE_TANGENTS_AT_EVERY_AXIS_M16

/-! Raw pullback of the single original H.g, H.T and H.F into the
global Cartesian exterior, for arbitrary matching. All tangent
columns are transported, including those along the two axes. -/
namespace EMClassification.KNParameters
open Set Function Filter Topology KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

theorem kn_actual_forward_public_chart_has_injective_true_tangent (H:ClassificationInput (M:=M) (S:=S))
    (p:KNParameters) (α θ:ℝ) (C:ActualKNForwardMatchedPair H p α θ) (x:M) (X:x∈H.outside) :
    Injective (mfderiv STModel KNLocalModel C.toFun x) := by
  have Y: C.toFun x∈KNregion p:=(C.read x X).choose
  have d:MDifferentiableAt STModel KNLocalModel C.toFun x:=
    (C.smooth.contMDiffAt (H.actualOutside_isOpen.mem_nhds X)).mdifferentiableAt (by simp)
  have e:MDifferentiableAt KNLocalModel STModel C.invFun (C.toFun x):=
    (C.inv_smooth.contMDiffAt ((knActualPublishedKNOpen p).isOpen.mem_nhds Y)).mdifferentiableAt (by simp)
  have cmp:C.invFun∘C.toFun=ᶠ[𝓝 x] id:=(H.actualOutside_isOpen.eventually_mem X).mono fun _ W=>C.left_inv W
  have md:mfderiv STModel STModel (C.invFun∘C.toFun) x=ContinuousLinearMap.id ℝ E:=
    (cmp.mfderiv_eq (I:=STModel) (I':=STModel)).trans (mfderiv_id (I:=STModel) (x:=x))
  have left:LeftInverse (mfderiv KNLocalModel STModel C.invFun (C.toFun x)) (mfderiv STModel KNLocalModel C.toFun x):=
    fun v=>(mfderiv_comp_apply x e d v).symm.trans (congrArg (fun q:E→L[ℝ]E=>q v) md)
  exact left.injective

theorem kn_actual_same_original_physical_Cartesian_match_reads_the_scaled_generator_and_both_signed_tensors
    (H:ClassificationInput (M:=M) (S:=S)) (p:KNParameters) (α θ:ℝ) (C:ActualKNForwardMatchedPair H p α θ) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    ∃F:ChartDiffeo H.outside (U:Set E),
      (∀x∈H.outside,(C.toFun x).2.1=‖spatialOf (F.toFun x)‖+P.M)∧
      ∀z:U, let x:=F.invFun z.val
        let J:=mfderiv STModel STModel F.invFun z.val
        J (eAxis 0)=α • H.T x ∧
        ∀u v:E,H.g x (J u) (J v)=chartB (knActualCompactWrittenMetric P) z.val u v ∧
          H.F x (J u) (J v)=chartB (knActualCartesianWrittenFaraday P (p.electric*Real.cos θ) (p.electric*Real.sin θ)) z.val u v := by
  intro P U
  let V:=knActualPublishedKNOpen p
  let c:=(knActualCartesianWrite P).symm.trans (knActualPublishedBLRead p)
  obtain ⟨F,rad,read⟩:=p.kn_actual_same_original_public_matching_has_its_actual_global_Cartesian_chart_and_Jacobian H α θ C
  refine ⟨F,rad,?_⟩
  intro z x J
  let K:=mfderiv STModel KNLocalModel C.toFun x
  let y:=C.toFun x
  let D:=mfderiv STModel KNLocalModel ((Subtype.val:V→KNCarrier)∘c) z
  have X:x∈H.outside:=F.mapsInv z.property
  obtain ⟨hy,T,G,M₀⟩:=C.read x X
  have y₁:y=(c z).val:=(read z).1
  have eq (v:E):(K (J v):ℝ×ℝ×EuclideanSpace ℝ (Fin 2))=D v:=(read z).2 v
  have sl (v:E):KNslots y (K (J v))=KNslots (c z).val (D v):=by rw [eq v,y₁]
  have k₀:=p.kn_actual_forward_public_chart_has_injective_true_tangent H α θ C x X
  have s₀:=kn_actual_five_public_slots_are_injective_at_every_true_exterior_point p y hy
  have slots:KNslots y (K (J (eAxis 0)))=(1,0,0):=(sl _).trans (kn_actual_public_Cartesian_write_sends_time_column_to_unit_stationary_slot p z)
  refine ⟨k₀ (s₀ (slots.trans T.symm)),?_⟩
  intro u v
  have identity (y':KNCarrier) (Y:y'∈KNregion p) (e:y'=(c z).val) (u v:E):
      p.metric (KNchartPoint p Y) (KNslots y' (D u)) (KNslots y' (D v))=chartB (knActualCompactWrittenMetric P) z.val u v ∧
      p.unitElectricRaw (KNchartPoint p Y) (KNslots y' (D u)) (KNslots y' (D v))=chartB (knActualCartesianWrittenFaraday P 1 0) z.val u v ∧
      KNPointStar p y' (D u) (D v)=chartB (knActualCartesianWrittenFaraday P 0 1) z.val u v:=by
    subst y'
    exact kn_actual_native_Cartesian_full_public_metric_electric_and_star_point p z u v
  have abc:=identity y hy y₁ u v
  constructor
  · have g':=G (J u) (J v)
    change H.g x (J u) (J v)=p.metric (KNchartPoint p hy) (KNslots y (K (J u))) (KNslots y (K (J v))) at g'
    rw [eq u,eq v] at g'
    exact g'.trans abc.1
  · have f':=M₀ (J u) (J v)
    change H.F x (J u) (J v)=p.electric*(Real.cos θ*p.unitElectricRaw (KNchartPoint p hy) (KNslots y (K (J u))) (KNslots y (K (J v)))+
      Real.sin θ*KNPointStar p y (K (J u)) (K (J v))) at f'
    rw [eq u,eq v,abc.2.1,abc.2.2] at f'
    rw [f',kn_actual_same_writing_dyonic_F_is_linear_in_signed_charges P (p.electric*Real.cos θ) (p.electric*Real.sin θ) z u v]
    ring

end
end EMClassification.KNParameters
#print axioms EMClassification.KNParameters.kn_actual_forward_public_chart_has_injective_true_tangent
#print axioms EMClassification.KNParameters.kn_actual_same_original_physical_Cartesian_match_reads_the_scaled_generator_and_both_signed_tensors
