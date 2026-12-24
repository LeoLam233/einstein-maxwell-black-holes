import DOC_ACTUAL_FLOWBOX_SMOOTH_PRODUCT
import TOD4_STATIONARY_CORE_ACTUAL_AFFINE_TIME_MOVES_ORIGINAL_NULL_TEMPORALITY_R3
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_RAW_COMPACT_CORE_PAYS_ITS_OWN_SMOOTH_STATIONARY_AVERAGE_AND_STRICT_FUTURE_JET_R6
import TOD4_TOD5_GRAPH_ACTUAL_THE_REAL_ENDPOINT_PLATEAUS_MAKE_THE_TRUE_AVERAGE_AFFINE_ON_WHOLE_NEARBY_STATIONARY_ORBIT_GERMS_R2

open Set Filter Function MeasureTheory Topology
open scoped Topology ContDiff Manifold Interval
namespace EMClassification
open Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 18000000 in
/-- C30R (time) pays one original affine temporal clock over a
neighborhood of any given compact orbit block. The prescribed
product is the original stationary one, its zero section is the
actual compact lift, and the affine extension agrees on a genuine
open germ with the one physical averaged function at that lift.
No maximal section or temporal coordinate on a distant end is
used as an input. -/
theorem ClassificationInput.actualGraph_every_original_compact_orbit_block_supplies_one_affine_temporal_clock_on_its_true_saturation
    (H : ClassificationInput (M:=M) (S:=S)) (x : SpaceModel) (xR : H.R<‖x‖) :
    let Q := OrbitSpace H.flow H.outside
    letI : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
    let D := H.actualOutsideOpen
    ∀ (e : D≃ℝ×Q) (_eS : ContMDiff STModel (RModel.prod CutModel) ∞ e)
      (_eI : ContMDiff (RModel.prod CutModel) STModel ∞ e.symm)
      (_flow : ∀ s q,(e.symm (s,q)).val=H.flow.eval s (e.symm (0,q)).val)
      (K : Set Q) (_KC : IsCompact K) (_KN : K.Nonempty),
    ∃ (O : Set Q) (u : M→ℝ),IsOpen O ∧ K⊆O∧ContMDiffOn STModel RModel ∞ u H.outside ∧
      (∀ (p : D) (s : ℝ),u (H.flow.eval s p.val)=s+u p.val) ∧
      ∀ (p : D),(e p).2∈O→∀ w : TVec p.val,FutureCausal H.g H.timeDirection p.val w→
        0<actualStationaryRealTangent (mfderiv STModel RModel u p.val w) := by
  classical
  dsimp only
  let Q := OrbitSpace H.flow H.outside
  let _ : ChartedSpace SpaceModel Q := H.actualOrbitChartedSpace
  let _ : IsManifold CutModel ∞ Q := H.actualOrbitIsManifold
  let _ : T2Space Q := H.actualOutsideOrbitT2
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace SpaceModel Q
  let D := H.actualOutsideOpen
  intro e eS eI flow K KC KN
  obtain ⟨L,LC,_,KL,_⟩ := exists_compact_closed_between KC (isOpen_univ : IsOpen (univ : Set Q)) (subset_univ K)
  let σ (q : Q) : D := e.symm (0,q)
  have σS : ContMDiff CutModel STModel ∞ σ := eI.comp (contMDiff_const.prodMk contMDiff_id)
  let K₀ : Set H.outside := σ '' L
  have K₀C : IsCompact K₀ := LC.image σS.continuous
  have K₀N : K₀.Nonempty := (KN.mono (KL.trans interior_subset)).image σ
  obtain ⟨R,R0,v,η,avg,vS,ηS,plate,A,avgS,AJ⟩ :=
    H.actualGraph_raw_original_compact_lift_supplies_its_own_smooth_average_with_strict_future_jet x xR K₀ K₀C K₀N
  let a (q : Q) := avg (σ q).val
  let W (p : ℝ×Q) := η (v (e.symm p).val)
  have Wc : Continuous W :=
    ηS.continuous.comp (vS.continuous.comp (continuous_subtype_val.comp eI.continuous))
  have ascent (s : ℝ) (p : D) :
      (e.symm (s+(e p).1,(e p).2)).val=H.flow.eval s p.val := by
    calc
      _=H.flow.eval (s+(e p).1) (σ (e p).2).val := flow _ _
      _=H.flow.eval s (H.flow.eval (e p).1 (σ (e p).2).val) := H.flow.add _ _ _
      _=H.flow.eval s (e.symm ((e p).1,(e p).2)).val := congrArg (H.flow.eval s) (flow _ _).symm
      _=H.flow.eval s p.val := by
        have et : ((e p).1,(e p).2)=e p := rfl
        rw [et,e.symm_apply_apply]
  have written (s : ℝ) (z : ℝ×Q) :
      (e.symm (s+z.1,z.2)).val=H.flow.eval s (e.symm z).val := by
    have L' := ascent s (e.symm z)
    rw [e.apply_symm_apply] at L'
    exact L'
  have through (z : ℝ×Q) :
      avg (e.symm z).val=∫ t in -R..R,W (t+z.1,z.2) := by
    rw [A,intervalIntegral.integral_const_mul]
    have J (t : ℝ) : η (v (H.flow.eval (-R+2*R*t) (e.symm z).val)) =
        W ((-R+2*R*t)+z.1,z.2) :=
      (congrArg (η∘v) (written (-R+2*R*t) z)).symm
    simp_rw [J]
    have M' := intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=1)
      (fun s=>W (s+z.1,z.2)) (2*R) (-R)
    simpa only [smul_eq_mul,mul_zero,add_zero,mul_one,show -R+2*R=R by ring] using M'
  have base (q : Q) : a q=∫ t in -R..R,W (t,q) := by
    simpa only [add_zero] using through (0,q)
  have atCut (q : Q) (qL : q∈L) :
      (fun p : ℝ×Q=>p.1+a p.2) =ᶠ[𝓝 ((0:ℝ),q)] (fun p=>avg (e.symm p).val) := by
    have S := plate (σ q) ⟨q,qL,rfl⟩
    have C : ∀ c : ℝ, Tendsto (fun p : ℝ×Q=>(e.symm p).val) (𝓝 (c,q)) (𝓝 ((e.symm (c,q)).val)) :=
      fun c=>(continuous_subtype_val.comp eI.continuous).continuousAt.tendsto
    have Lo₀ : ∀ᶠ u : M in 𝓝 ((e.symm (-R,q)).val),η (v u)=0 := by
      rw [flow (-R) q]
      exact S.1
    have Hi₀ : ∀ᶠ u : M in 𝓝 ((e.symm (R,q)).val),η (v u)=1 := by
      rw [flow R q]
      exact S.2
    have Lo : W=ᶠ[𝓝 ((-R),q)] (fun _=>0) := (C (-R)).eventually Lo₀
    have Hi : W=ᶠ[𝓝 (R,q)] (fun _=>1) := (C R).eventually Hi₀
    filter_upwards [actualGraph_true_stationary_average_is_exactly_affine_near_the_same_cut_when_its_real_end_caps_are_flat W Wc R q Lo Hi] with p P
    rw [base,through]
    exact P.symm
  let U₀ (p : D) := (e p).1+a (e p).2
  let u (p : M) := if P : p∈H.outside then U₀ ⟨p,P⟩ else 0
  have uEq (p : D) : u p.val=U₀ p := by
    have Y : p.val∈H.outside := p.property
    simp only [u,dite_eq_left Y]
  have rs : ContMDiff STModel RModel ∞ U₀ := by
    have aS : ContMDiff CutModel RModel ∞ a :=
      avgS.comp ((contMDiff_subtype_val (I:=STModel) (U:=H.actualOutsideOpen)).comp σS)
    exact (contMDiff_fst.comp eS).add (aS.comp (contMDiff_snd.comp eS))
  have us (p : D) : ContMDiffAt STModel RModel ∞ u p.val := by
    have su : ContMDiffAt STModel RModel ∞ (fun q : D=>u q.val) p :=
      rs.contMDiffAt.congr_of_eventuallyEq (Eventually.of_forall uEq)
    exact (contMDiffAt_subtype_iff (I:=STModel) (I':=RModel) (U:=H.actualOutsideOpen) (f:=u)).mp su
  have affine (p : D) (s : ℝ) : u (H.flow.eval s p.val)=s+u p.val := by
    let q : D := ⟨H.flow.eval s p.val,H.outside_stationary s p.property⟩
    have qE : q=e.symm (s+(e p).1,(e p).2) := Subtype.ext (ascent s p).symm
    calc
      u (H.flow.eval s p.val)=U₀ q := uEq q
      _=s+U₀ p := by
        rw [qE]
        change (e (e.symm (s+(e p).1,(e p).2))).1+a (e (e.symm (s+(e p).1,(e p).2))).2=s+((e p).1+a (e p).2)
        rw [e.apply_symm_apply]
        ring
      _=s+u p.val := by rw [uEq]
  have agree (q : Q) (Q : q∈L) : u=ᶠ[𝓝 (σ q).val]avg := by
    have src : e (σ q)=(0,q) := e.apply_symm_apply _
    have v : ∀ᶠ p : D in 𝓝 (σ q),u p.val=avg p.val := by
      have C : Tendsto e (𝓝 (σ q)) (𝓝 ((0:ℝ),q)) := by
        rw [←src]
        exact eS.continuous.continuousAt.tendsto
      filter_upwards [C.eventually (atCut q Q)] with p P
      rw [uEq]
      change (e p).1+a (e p).2=avg (e.symm (e p)).val at P
      rw [e.symm_apply_apply] at P
      exact P
    change (Subtype.val : D→M) ⁻¹' {p | u p=avg p} ∈ 𝓝 (σ q) at v
    rw [nhds_subtype_eq_comap] at v
    obtain ⟨N,NN,sub⟩ := mem_comap.mp v
    filter_upwards [NN,(H.actualOutside_isOpen).eventually_mem (σ q).property] with p PN PD
    exact sub (show (⟨p,PD⟩ : D)∈(Subtype.val : D→M) ⁻¹' N from PN)
  refine ⟨interior L,u,isOpen_interior,KL,fun p P=>(us ⟨p,P⟩).contMDiffWithinAt,affine,?_⟩
  intro p P w Wp
  let q := (e p).2
  let t := (e p).1
  have qp : q∈L := interior_subset P
  have QK : σ q∈K₀ := ⟨q,qp,rfl⟩
  have eq : H.flow.eval t (σ q).val=p.val := by
    rw [←flow t q]
    change (e.symm ((e p).1,(e p).2)).val=p.val
    have z : ((e p).1,(e p).2)=e p := Prod.eta _
    rw [z,e.symm_apply_apply]
  have shift : (u∘H.flow.eval (-t))=ᶠ[𝓝 (H.flow.eval t (σ q).val)] (fun y=>u y-t) := by
    rw [eq]
    filter_upwards [H.actualOutside_isOpen.eventually_mem p.property] with y Y
    change u (H.flow.eval (-t) y)=u y-t
    exact (affine ⟨y,Y⟩ (-t)).trans (by ring)
  have localPositive : ∀ v : TVec (σ q).val,FutureCausal H.g H.timeDirection (σ q).val v→
      0<actualStationaryRealTangent (mfderiv STModel RModel u (σ q).val v) := by
    intro v V
    rw [(agree q qp).mfderiv_eq]
    exact (AJ (σ q) QK).2 v V
  have Dp : MDifferentiableAt STModel RModel u (H.flow.eval t (σ q).val) := by
    rw [eq]; exact (us p).mdifferentiableAt (by simp)
  have P := H.actual_stationary_affine_time_translates_original_temporality
    u (σ q).val t ((us (σ q)).mdifferentiableAt (by simp)) Dp shift localPositive
  rw [eq] at P
  exact P w Wp

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraph_every_original_compact_orbit_block_supplies_one_affine_temporal_clock_on_its_true_saturation
