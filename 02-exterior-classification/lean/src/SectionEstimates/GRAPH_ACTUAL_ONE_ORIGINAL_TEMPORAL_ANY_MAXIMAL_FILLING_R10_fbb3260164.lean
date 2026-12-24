import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import TOD4_STATIONARY_END_TIME_ACTUAL_SMOOTH_ABS_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_SAME_INITIAL_ANNULI_AND_THEIR_TRUE_CAUSAL_DIAMOND_FIX_THE_CORE_CLOCK_OFFSET_BEFORE_THE_LATER_MATCHING_CUTOFF_R8
import TOD4_TOD5_GRAPH_ACTUAL_THE_TWO_SLOW_OFFSETS_AND_ONE_SMOOTH_MATCH_PRESERVE_THE_TRUE_TEMPORAL_CONE_IN_EACH_ORIGINAL_SCALED_END_ROOM_R2
import TOD4_TOD5_GRAPH_ACTUAL_THE_NATIVE_MARKED_LOG_RADIUS_COLLARS_LEAVE_ONE_COMPACT_CORE_AND_EXACT_OPEN_INITIAL_AND_FINAL_SWITCHING_WINDOWS_R4
import TOD4_TOD5_GRAPH_ACTUAL_ONE_LONG_ORIGINAL_LOG_RADIUS_TRANSITION_PAYS_BOTH_STATIONARY_OFFSETS_WITH_EXACT_PLATEAUS_AND_ARBITRARILY_SMALL_TRUE_DERIVATIVES_R3

open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification
open Tod4
noncomputable section

variable {M S ι : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

private theorem actualGraph_softMax_same_physical_smooth_germ
    (m : ActualStationarySmoothAbs) (p : M) (f g : M→ℝ)
    (F : ContMDiffAt STModel RModel ∞ f p) (G : ContMDiffAt STModel RModel ∞ g p) :
    ContMDiffAt STModel RModel ∞ (fun x=>m.softMax (f x) (g x)) p := by
  have V : ContMDiff RModel RModel ∞ m.value := contMDiff_iff_contDiff.mpr m.smooth
  have D : ContMDiff RModel RModel ∞ (fun r : ℝ=>r/2) :=
    contMDiff_iff_contDiff.mpr (contDiff_id.div_const _)
  exact D.contMDiffAt.comp p ((F.add G).add (V.contMDiffAt.comp p (F.sub G)))

set_option maxHeartbeats 26000000 in
/-- C30R §5: construct the single original stationary temporal
function, with its true smooth affine product and exact deep-end
time germs, from the physical end atlas. The bound on the initial
zero-time annuli is fixed before enlarging the compact core through
the final annuli. No global maximal section, separately chosen
stationary product, or timelike Killing vector is an input. -/
theorem ClassificationInput.actualGraph_the_original_physical_end_atlas_and_one_fixed_far_line_give_one_global_temporal_stationary_product
    (H : ClassificationInput (M:=M) (S:=S)) (z : SpaceModel) (zR : H.R<‖z‖) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let D := H.actualOutsideOpen
    ∀ (A : ActualGraphNativeLogClockCollars Q ι) (t ℓ : ι→M→ℝ)
      (_tS : ∀ (i : ι) (p : D),H.actualOrbitProjection p∈A.room i→ContMDiffAt STModel RModel ∞ (t i) p.val)
      (_lS : ∀ (i : ι) (p : D),H.actualOrbitProjection p∈A.room i→ContMDiffAt STModel RModel ∞ (ℓ i) p.val)
      (_lRead : ∀ (i : ι) (p : D),H.actualOrbitProjection p∈A.room i→ℓ i p.val=A.depth i (H.actualOrbitProjection p))
      (_tAff : ∀ (i : ι) (p : D),H.actualOrbitProjection p∈A.room i→
        ∀ s : ℝ,t i (H.flow.eval s p.val)=s+t i p.val)
      (_tPos : ∀ (i : ι) (p : D),H.actualOrbitProjection p∈A.room i→
        ∀ w : TVec p.val,FutureCausal H.g H.timeDirection p.val w→
          0<actualStationaryRealTangent (mfderiv STModel RModel (t i) p.val w))
      (_price : ∀ i,∃ c>0,∃ C>0,∀ p : D,H.actualOrbitProjection p∈A.room i→
        ∃ L : SpaceTimeModel≃L[ℝ]SpaceTimeModel,
        let T := fderiv ℝ (actualGraphWriteOwnEndClock p.val L (t i)) 0
        let R := fderiv ℝ (actualGraphWriteOwnEndClock p.val L (ℓ i)) 0
        Metric.ball T (c*‖T‖)⊆H.actualGraphOwnScaledTemporalCone p.val L ∧ ‖R‖≤C*‖T‖),
    ∃ (τ : M→ℝ) (E : D≃ℝ×Q) (endStart : ι→ℝ),
      ContMDiffOn STModel RModel ∞ τ H.outside ∧
      ContMDiff STModel (RModel.prod CutModel) ∞ E ∧
      ContMDiff (RModel.prod CutModel) STModel ∞ E.symm ∧
      (∀ p,E p=(τ p.val,H.actualOrbitProjection p)) ∧
      (∀ s q,(E.symm (s,q)).val=H.flow.eval s (E.symm (0,q)).val) ∧
      (∀ (p : D) w,FutureCausal H.g H.timeDirection p.val w→
        0<actualStationaryRealTangent (mfderiv STModel RModel τ p.val w)) ∧
      ∀ (i : ι) (p : D),H.actualOrbitProjection p∈A.above i (endStart i)→τ=ᶠ[𝓝 p.val](t i) := by
  classical
  dsimp only
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  let D := H.actualOutsideOpen
  intro A t ℓ tS lS lRead tAff tPos price
  obtain ⟨_,_,e,eS,eI,eRead,flow⟩ := H.actualSmoothAffineProduct
  have idπ (p : D) : (e p).2=H.actualOrbitProjection p := congrArg Prod.snd (eRead p)
  have atπ (a : ℝ) (q : Q) : H.actualOrbitProjection (e.symm (a,q))=q := by
    rw [←idπ,e.apply_symm_apply]
  let zeroCut (q : Q) : D := e.symm (0,q)
  let ti (i : ι) (q : Q) := t i (zeroCut q).val
  let anchor (i : ι) (q : Q) := e.symm (-(ti i q),q)
  have zeroS : ContMDiff CutModel STModel ∞ zeroCut := eI.comp (contMDiff_const.prodMk contMDiff_id)
  have zVal : ContMDiff CutModel STModel ∞ (fun q : Q=>(zeroCut q).val) :=
    (contMDiff_subtype_val (I:=STModel) (U:=D)).comp zeroS
  have sroom (i : ι) {q : Q} (T : q∈A.initialClosedSlab i) : q∈A.room i := T.1
  have ac (i : ι) : ContinuousOn (anchor i) (A.initialClosedSlab i) := by
    have v : ContinuousOn (ti i) (A.initialClosedSlab i) := by
      intro q Q'
      have s := tS i (zeroCut q) (by change H.actualOrbitProjection (e.symm (0,q))∈A.room i; rw [atπ]; exact sroom i Q')
      have ts : ContinuousAt (t i) (zeroCut q).val := s.continuousAt
      have zs : ContinuousAt (fun r : Q=>(zeroCut r).val) q := zVal.continuous.continuousAt
      have tz := ts.tendsto.comp zs.tendsto
      exact (show ContinuousAt (ti i) q from tz).continuousWithinAt
    exact eI.continuous.comp_continuousOn (v.neg.prodMk continuousOn_id)
  let K₀ := ⋃ i,anchor i '' A.initialClosedSlab i
  have K₀C : IsCompact K₀ :=
    isCompact_iUnion (fun i=>(A.initialClosedSlab_compact i).image_of_continuousOn (ac i))
  obtain ⟨B,Bp,core⟩ :=
    H.actualGraph_the_initial_native_annuli_fix_a_stationary_temporal_core_clock_bound_before_any_later_transition
      z zR e eS eI flow K₀ K₀C
  choose c cp C Cp Pay using price
  have δp (i : ι) : 0<c i/(2*C i) := div_pos (cp i) (mul_pos (by norm_num) (Cp i))
  have Ls (i : ι) :=
    actualGraph_the_original_log_radius_admits_both_explicit_end_offsets_on_one_finite_long_transition
      (A.start i+1) B (c i/(2*C i)) Bp (δp i)
  choose Wp Wp0 a b _ _ aS bS low high bound using Ls
  let f (i : ι) := A.start i+1+Wp i
  have fp (i : ι) : A.start i+1≤f i := le_add_of_nonneg_right (Wp0 i).le
  obtain ⟨I,K,KC,IK,BK,cover,tailAway,separate,initial,deep⟩ := A.own_finite_marked_end_windows f fp
  obtain ⟨O,u,_,KO,uS,_,uA,uP,uB⟩ := core K KC
  let uPhase (z : ℝ×Q) := z.1+u (zeroCut z.2).val
  let tPhase (i : ι) (z : ℝ×Q) := z.1+ti i z.2
  have uPhaseRead (z : ℝ×Q) : uPhase z=u (e.symm z).val := by
    rw [show z=(z.1,z.2) from rfl,flow,uA]
  have tPhaseRead (i : ι) (z : ℝ×Q) (P : z.2∈A.room i) : tPhase i z=t i (e.symm z).val := by
    have p : H.actualOrbitProjection (zeroCut z.2)∈A.room i := by
      change H.actualOrbitProjection (e.symm (0,z.2))∈A.room i
      rw [atπ]
      exact P
    rw [show z=(z.1,z.2) from rfl,flow,tAff i (zeroCut z.2) p]
  have near0 (i : ι) (p : ℝ×Q) (P : p.2∈A.initialClosedSlab i) :
      |uPhase p-tPhase i p|<B := by
    have h : anchor i p.2∈K₀ := mem_iUnion.mpr ⟨i,p.2,P,rfl⟩
    have v := uB (anchor i p.2) h
    have Q : u (anchor i p.2).val=uPhase p-tPhase i p := by
      rw [←uPhaseRead (-(ti i p.2),p.2)]
      change -(ti i p.2)+u (zeroCut p.2).val=(p.1+u (zeroCut p.2).val)-(p.1+ti i p.2)
      ring
    rwa [Q] at v
  let m := actualStationaryTimeMatchingSmoothAbs
  let Cvr : ActualStationaryEndTimeCover Q ι :=
    { interior := I
      band := fun i=>A.between i (f i+2)
      tail := fun i=>A.above i (f i+1)
      cover := cover
      endSeparate := separate
      tailAway := tailAway
      corePhase := uPhase
      endPhase := tPhase
      a := fun i q=>a i (A.depth i q)
      b := fun i q=>b i (A.depth i q)
      bound := fun _=>B
      coreBand := fun i p P Q=>by
        have J := initial i p.2 P Q
        have lo : A.depth i p.2≤A.start i+1 := J.2.2
        exact ⟨(near0 i p J).le,(low i _ lo).1,(low i _ lo).2⟩
      bandTail := fun i q _ T=>high i _ (deep i q T).le }
  have up (s : ℝ) (p : ℝ×Q) : Cvr.corePhase (s+p.1,p.2)=s+Cvr.corePhase p := by
    change s+p.1+u (zeroCut p.2).val=s+(p.1+u (zeroCut p.2).val)
    ring
  have tp (i : ι) (s : ℝ) (p : ℝ×Q) : Cvr.endPhase i (s+p.1,p.2)=s+Cvr.endPhase i p := by
    change s+p.1+ti i p.2=s+(p.1+ti i p.2)
    ring
  let τ (x : M) := if P : x∈D then Cvr.gluedPhase m (e ⟨x,P⟩) else 0
  have τp (p : D) : τ p.val=Cvr.gluedPhase m (e p) := by
    change (if P : p.val∈D then Cvr.gluedPhase m (e ⟨p.val,P⟩) else 0)=_
    rw [dite_eq_left p.property]
  let body : ActualStationaryEndTimePatch ι→M→ℝ
    | .core => u
    | .band i => fun p=>m.matchTime (t i p) (u p) (a i (ℓ i p)) (b i (ℓ i p))
    | .endTime i => t i
  have eqPoint (k : ActualStationaryEndTimePatch ι) (p : D) (P : (e p).2∈Cvr.domain k) :
      τ p.val=body k p.val := by
    rw [τp,Cvr.gluedPhase_same m k (e p) P]
    cases k with
    | core =>
      change uPhase (e p)=u p.val
      rw [uPhaseRead,e.symm_apply_apply]
    | endTime i =>
      have H' : (e p).2∈A.room i := P.1
      change tPhase i (e p)=t i p.val
      rw [tPhaseRead i (e p) H',e.symm_apply_apply]
    | band i =>
      have H' : (e p).2∈A.room i := P.1
      have H'' : H.actualOrbitProjection p∈A.room i := idπ p ▸ H'
      change m.matchTime (tPhase i (e p)) (uPhase (e p)) (a i (A.depth i (e p).2)) (b i (A.depth i (e p).2))=
        m.matchTime (t i p.val) (u p.val) (a i (ℓ i p.val)) (b i (ℓ i p.val))
      rw [tPhaseRead i (e p) H',uPhaseRead,e.symm_apply_apply,lRead i p H'',idπ]
  have germ (k : ActualStationaryEndTimePatch ι) (p : D) (P : (e p).2∈Cvr.domain k) :
      τ=ᶠ[𝓝 p.val](body k) := by
    let U : Set D := {q | (e q).2∈Cvr.domain k}
    have Uo : IsOpen U := (Cvr.domain k).isOpen.preimage (continuous_snd.comp eS.continuous)
    have V := H.actualOutside_isOpen.isOpenMap_subtype_val U Uo
    filter_upwards [V.eventually_mem (show p.val∈(Subtype.val : D→M) '' U from ⟨p,P,rfl⟩)] with x X
    obtain ⟨q,Q,rfl⟩ := X
    exact eqPoint k q Q
  have bodySD (k : ActualStationaryEndTimePatch ι) (p : D) (P : (e p).2∈Cvr.domain k) :
      ContMDiffAt STModel RModel ∞ (body k) p.val ∧
      ∀ w : TVec p.val,FutureCausal H.g H.timeDirection p.val w→
        0<actualStationaryRealTangent (mfderiv STModel RModel (body k) p.val w) := by
    have U := uS.contMDiffAt (H.actualOutside_isOpen.mem_nhds p.property)
    cases k with
    | core => exact ⟨U,uP p (KO (IK P))⟩
    | endTime i =>
      have H' : H.actualOrbitProjection p∈A.room i := idπ p ▸ P.1
      exact ⟨tS i p H',tPos i p H'⟩
    | band i =>
      have H' : H.actualOrbitProjection p∈A.room i := idπ p ▸ P.1
      have F := tS i p H'
      have L := lS i p H'
      have aD : ContMDiff RModel RModel ∞ (a i) := contMDiff_iff_contDiff.mpr (aS i)
      have bD : ContMDiff RModel RModel ∞ (b i) := contMDiff_iff_contDiff.mpr (bS i)
      have aa := F.add (aD.contMDiffAt.comp p.val L)
      have bb := F.add (bD.contMDiffAt.comp p.val L)
      have minn : ContMDiffAt STModel RModel ∞ (fun q=>m.softMin (u q) (t i q+b i (ℓ i q))) p.val :=
        (actualGraph_softMax_same_physical_smooth_germ m p.val _ _ U.neg bb.neg).neg
      have smooth := actualGraph_softMax_same_physical_smooth_germ m p.val _ _ aa minn
      obtain ⟨rev,cap,ratio⟩ := Pay i p H'
      have ha := H.actualGraph_the_original_scaled_end_room_preserves_its_temporality_under_one_exact_core_end_matching
        p.val rev (t i) u (ℓ i) (a i) (b i)
        (F.mdifferentiableAt (by simp)) (U.mdifferentiableAt (by simp)) (L.mdifferentiableAt (by simp))
        ((aS i).differentiable (by simp) _) ((bS i).differentiable (by simp) _)
        (tPos i p H') (uP p (KO (BK i P))) (c i) (C i) (cp i) (Cp i)
        cap ratio (bound i _).1 (bound i _).2 m
      exact ⟨smooth,ha⟩
  have τAt (p : D) : ContMDiffAt STModel RModel ∞ τ p.val := by
    obtain ⟨k,P⟩ := Cvr.coverAt (e p).2
    exact (bodySD k p P).1.congr_of_eventuallyEq (germ k p P)
  have τFuture (p : D) (w : TVec p.val) (W : FutureCausal H.g H.timeDirection p.val w) :
      0<actualStationaryRealTangent (mfderiv STModel RModel τ p.val w) := by
    obtain ⟨k,P⟩ := Cvr.coverAt (e p).2
    rw [(germ k p P).mfderiv_eq]
    exact (bodySD k p P).2 w W
  let β (q : Q) := τ (zeroCut q).val
  have βS : ContMDiff CutModel RModel ∞ β := fun q=>(τAt (zeroCut q)).comp q zVal.contMDiffAt
  have clock (p : D) : τ p.val=(e p).1+β (e p).2 := by
    rw [τp]
    change Cvr.gluedPhase m (e p)=(e p).1+τ (zeroCut (e p).2).val
    rw [τp (zeroCut (e p).2),show e (zeroCut (e p).2)=(0,(e p).2) from e.apply_symm_apply _]
    have E := Cvr.gluedPhase_same_original_affine_shift m up tp (e p).1 (0,(e p).2)
    simpa only [add_zero] using E
  let L : (ℝ×Q)≃(ℝ×Q) :=
    { toFun := fun z=>(z.1+β z.2,z.2)
      invFun := fun z=>(z.1-β z.2,z.2)
      left_inv := fun z=>Prod.ext (add_sub_cancel_right z.1 (β z.2)) rfl
      right_inv := fun z=>Prod.ext (sub_add_cancel z.1 (β z.2)) rfl }
  have forward : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ L :=
    (contMDiff_fst.add (βS.comp contMDiff_snd)).prodMk contMDiff_snd
  have inverse : ContMDiff (RModel.prod CutModel) (RModel.prod CutModel) ∞ L.symm :=
    (contMDiff_fst.sub (βS.comp contMDiff_snd)).prodMk contMDiff_snd
  let E := e.trans L
  refine ⟨τ,E,(fun i=>f i+1),fun p P=>(τAt ⟨p,P⟩).contMDiffWithinAt,
    forward.comp eS,eI.comp inverse,fun p=>Prod.ext (clock p).symm (idπ p),?_,τFuture,?_⟩
  · intro s q
    change (e.symm (s-β q,q)).val=H.flow.eval s (e.symm (0-β q,q)).val
    rw [flow (s-β q) q,flow (0-β q) q,←H.flow.add]
    rw [show s+(0-β q)=s-β q by ring]
  · intro i p P
    exact germ (.endTime i) p ((idπ p).symm ▸ P)

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraph_the_original_physical_end_atlas_and_one_fixed_far_line_give_one_global_temporal_stationary_product
