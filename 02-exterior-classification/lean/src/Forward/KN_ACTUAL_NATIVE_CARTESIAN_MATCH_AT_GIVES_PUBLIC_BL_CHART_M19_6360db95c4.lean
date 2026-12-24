
import TOD2_REALIZATION_KN_ACTUAL_PUBLIC_STAR_EQUALS_NATIVE_MAGNETIC_PENCIL_R3_M5
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_CARTESIAN_DYONIC_LINEARITY_AND_TIME_R2_M1
import TOD2_REALIZATION_ACTUAL_RESTRICT_OPEN_EXTENSION_SMOOTH_WITH_EXACT_MFDERIV_R2_M1
import TOD2_REALIZATION_ACTUAL_CARTESIAN_BOTH_MANIFOLD_DERIVATIVES_ARE_RECIPROCAL

/-! Reverse the explicit spherical coordinate writing of any original
Cartesian KN match at an arbitrary positive stationary scale. This
will also realize the k=1 MP (extreme Reissner--Nordstrom) case in
the public one-end KN branch. -/
namespace EMClassification.KNConverse
open Set Function Filter Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
local notation "E" => SpaceTimeModel
variable {M S:Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold STModel ∞ M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold CutModel ∞ S]

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_original_Cartesian_Kerr_Newman_fields_at_their_actual_scale_give_public_BL_matching
    (p:KNParameters) (qe qm θ:ℝ) (mag:p.magnetic=0)
    (qE:qe=p.electric*Real.cos θ) (qM:qm=p.electric*Real.sin θ)
    (H:ClassificationInput (M:=M) (S:=S)) (α:ℝ) (N:NormalizesAtEnd H α) :
    let P:=p.toPhysicalConverse
    let U:=knActualShiftedFourCartesianOpen P
    ∀(f:U→M) (_I:IsOpenEmbedding f) (_O:H.outside=range f)
      (C:ChartDiffeo (range f) (U:Set E)) (_z₀:U) (J:U→E≃L[ℝ]E),
      (∀z:U,C.toFun (f z)=z.val∧C.invFun z.val=f z)→
      (∀z:U,∀u:E,(mfderiv STModel STModel C.invFun z.val u:E)=J z u)→
      (∀z:U,(α • H.T (f z):E)=J z (eAxis 0))→
      (∀z u v,H.g (f z) (J z u) (J z v)=chartB (knActualCompactWrittenMetric P) z.val u v)→
      (∀z u v,H.F (f z) (J z u) (J z v)=chartB (knActualCartesianWrittenFaraday P qe qm) z.val u v)→
      MatchesElectricKNAt H p α θ := by
  intro P U f I O C z₀ J C₀ C₁ T G F
  let X:=KNExteriorCarrier P
  let V:=knActualPublishedKNOpen p
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let a:=(knActualCartesianWrite P).symm
  let b:=knActualPublishedBLRead p
  let c:=a.trans b
  let h:=Subtype.val∘c
  let u:=originalActualExtendOpenSubtype U z₀
  let v:=originalActualExtendOpenSubtype V (c z₀)
  obtain ⟨au,us,du⟩:=original_actual_extend_open_subtype_value_and_derivative (I:=STModel) U z₀
  obtain ⟨av,vs,_⟩:=original_actual_extend_open_subtype_value_and_derivative (I:=KNLocalModel) V (c z₀)
  obtain ⟨aS,aI⟩:=kn_actual_entire_Cartesian_write_and_inverse_are_smooth P
  obtain ⟨bS,bI⟩:=kn_actual_published_open_read_are_smooth_actual_inverse p
  have cS:ContMDiff STModel KNLocalModel ∞ c:=bS.comp aI
  have cI:ContMDiff KNLocalModel STModel ∞ c.symm:=aS.comp bI
  have hS:ContMDiff STModel KNLocalModel ∞ h:=
    (contMDiff_subtype_val (I:=KNLocalModel) (U:=V)).comp cS
  let F₀:M→KNCarrier:=h∘(u∘C.toFun)
  let G₀:KNCarrier→M:=C.invFun∘((Subtype.val:U→E)∘(c.symm∘v))
  have Fu (z:U):u (C.toFun (f z))=z:=by rw [(C₀ z).1]; exact au z
  have F₁ (z:U):F₀ (f z)=(c z).val:=congrArg h (Fu z)
  have G₁ (z:V):G₀ z.val=f (c.symm z):=by
    change C.invFun ((c.symm (v z.val)).val)=_
    exact (congrArg (fun s:V=>C.invFun (c.symm s).val) (av z)).trans (C₀ (c.symm z)).2
  have dx (z:U) (w:E):(mfderiv STModel STModel C.toFun (f z) (J z w):E)=w:=
    original_actual_native_chart_reciprocal_derivative_from_same_inverse U f I C C₀ J C₁ z w
  have Gs : ContMDiffOn KNLocalModel STModel ∞ G₀ (KNregion p):=by
    apply C.inv_smooth.comp
    · exact (contMDiff_subtype_val (I:=STModel) (U:=U)).comp_contMDiffOn (cI.comp_contMDiffOn vs)
    · intro _ _
      exact (c.symm (v _)).property
  have Fs : ContMDiffOn STModel KNLocalModel ∞ F₀ (range f):=
    hS.comp_contMDiffOn (us.comp C.smooth C.mapsTo)
  refine ⟨mag,N,F₀,G₀,?_,?_,?_,O.symm ▸ Fs,Gs,?_⟩
  · intro x X₀
    rw [O]
    exact ⟨c.symm ⟨x,X₀⟩,(G₁ ⟨x,X₀⟩).symm⟩
  · rw [O]
    rintro _ ⟨z,rfl⟩
    rw [F₁,G₁,c.symm_apply_apply]
  · intro x X₀
    exact (congrArg F₀ (G₁ ⟨x,X₀⟩)).trans ((F₁ (c.symm ⟨x,X₀⟩)).trans
      (congrArg Subtype.val (c.apply_symm_apply ⟨x,X₀⟩)))
  intro x X₀
  rw [O] at X₀
  obtain ⟨z,rfl⟩:=X₀
  have X₁ : F₀ (f z)∈KNregion p:=(F₁ z).symm ▸ (c z).property
  refine ⟨X₁,?_⟩
  let d:=mfderiv STModel KNLocalModel F₀ (f z)
  let D:=mfderiv STModel KNLocalModel h z
  have e (w:E) :
      let H₀:=ℝ×ℝ×EuclideanSpace ℝ (Fin 2)
      (d (J z w):H₀)=D w := by
    intro Y
    have oc:MDifferentiableAt STModel STModel C.toFun (f z):=
      ((C.smooth.contMDiffAt (I.isOpen_range.mem_nhds (mem_range_self z)))).mdifferentiableAt (by simp)
    have ou:MDifferentiableAt STModel STModel u (C.toFun (f z)):=
      (us.contMDiffAt (U.isOpen.mem_nhds (C.mapsTo (mem_range_self z)))).mdifferentiableAt (by simp)
    have ou₀:MDifferentiableAt STModel STModel (u∘C.toFun) (f z):=ou.comp _ oc
    have od:MDifferentiableAt STModel KNLocalModel h z:=hS.contMDiffAt.mdifferentiableAt (by simp)
    have K := mfderiv_comp_apply_of_eq (f z) od ou₀ (Fu z) (J z w)
    have A := mfderiv_comp_apply (f z) ou oc (J z w)
    have W : (mfderiv STModel STModel (u∘C.toFun) (f z) (J z w):E)=w:=
      A.trans ((congrArg (fun t:E=>(mfderiv STModel STModel u (C.toFun (f z)) t:E)) (dx z w)).trans
        (du _ (C.mapsTo (mem_range_self z)) w))
    exact K.trans (congrArg (fun r:E=>(D r:Y)) W)
  have tg := kn_actual_public_Cartesian_write_sends_time_column_to_unit_stationary_slot p z
  let K:=ℝ×ℝ×EuclideanSpace ℝ (Fin 2)
  have publicAt (y:KNCarrier) (hy:y∈KNregion p) (eqy:y=(c z).val) (w v:E) :
      p.metric (KNchartPoint p hy) (KNslots y (D w:K)) (KNslots y (D v:K))=chartB (knActualCompactWrittenMetric P) z.val w v ∧
      p.unitElectricRaw (KNchartPoint p hy) (KNslots y (D w:K)) (KNslots y (D v:K))=chartB (knActualCartesianWrittenFaraday P 1 0) z.val w v ∧
      KNPointStar p y (D w:K) (D v:K)=chartB (knActualCartesianWrittenFaraday P 0 1) z.val w v := by
    subst y
    exact kn_actual_native_Cartesian_full_public_metric_electric_and_star_point p z w v
  have GM (w v:E): p.metric (KNchartPoint p X₁) (KNslots (F₀ (f z)) (d (J z w)))
      (KNslots (F₀ (f z)) (d (J z v)))=chartB (knActualCompactWrittenMetric P) z.val w v:=by
    rw [e w,e v]
    exact (publicAt _ X₁ (F₁ z) w v).1
  have FS (w v:E):
      p.unitElectricRaw (KNchartPoint p X₁) (KNslots (F₀ (f z)) (d (J z w)))
        (KNslots (F₀ (f z)) (d (J z v)))=chartB (knActualCartesianWrittenFaraday P 1 0) z.val w v ∧
      KNPointStar p (F₀ (f z)) (d (J z w)) (d (J z v))=
        chartB (knActualCartesianWrittenFaraday P 0 1) z.val w v:=by
    rw [e w,e v]
    exact (publicAt _ X₁ (F₁ z) w v).2
  refine ⟨?_,?_,?_⟩
  · change KNslots (F₀ (f z)) (d (α • H.T (f z)))=(1,0,0)
    rw [T z,e (eAxis 0),F₁ z]
    exact tg
  · intro w v
    rw [←(J z).apply_symm_apply w,←(J z).apply_symm_apply v,G,GM]
  · intro w v
    let w₀:E:=(J z).symm w
    let v₀:E:=(J z).symm v
    let lhs (w v:E):=H.F (f z) w v
    let rhs (w v:E):=p.electric*(Real.cos θ*p.unitElectricRaw (KNchartPoint p X₁)
      (KNslots (F₀ (f z)) (d w)) (KNslots (F₀ (f z)) (d v))+
      Real.sin θ*KNPointStar p (F₀ (f z)) (d w) (d v))
    change lhs w v=rhs w v
    have step : lhs (J z w₀) (J z v₀)=rhs (J z w₀) (J z v₀):=by
      change H.F (f z) (J z w₀) (J z v₀) = p.electric*(_+_)
      rw [F,kn_actual_same_writing_dyonic_F_is_linear_in_signed_charges P qe qm z,
        (FS w₀ v₀).1,(FS w₀ v₀).2,qE,qM]
      ring
    exact (congrArg₂ lhs ((J z).apply_symm_apply w).symm ((J z).apply_symm_apply v).symm).trans
      (step.trans (congrArg₂ rhs ((J z).apply_symm_apply w) ((J z).apply_symm_apply v)))

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_original_Cartesian_Kerr_Newman_fields_at_their_actual_scale_give_public_BL_matching
