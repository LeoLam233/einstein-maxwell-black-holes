import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_TWO_WAY_COMPACT_STATIONARY_TUBE_HAS_ONE_SMOOTH_PHYSICAL_TEMPORAL_FUNCTION_WITH_ITS_OWN_SIGNED_CAPS_R6
import TOD4_TOD5_GRAPH_ACTUAL_THE_ORIGINAL_COMPACT_STATIONARY_TUBE_PAYS_ITS_ONE_SMOOTH_WEIGHTED_TEMPORAL_AVERAGE_AND_TRUE_UNIT_KILLING_COLUMN_R3
import TOD4_STATIONARY_END_TIME_ACTUAL_SLOW_OFFSETS_R3

open Set Filter Function MeasureTheory Topology
open scoped Topology ContDiff Manifold Interval
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace SpaceTimeModel M] [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

set_option maxHeartbeats 9000000 in
/-- Apply C30R (time) to the same raw original compact lift. The
temporary zero extension cuts off outside one genuine open temporal
room and agrees as a smooth germ throughout the complete integration
tube. The collapsed outer cutoff implements only the sign levels;
it never changes the physical temporal function on the tube. -/
theorem ClassificationInput.actualGraph_raw_original_compact_lift_supplies_its_own_smooth_average_with_strict_future_jet
    (H : ClassificationInput (M:=M) (S:=S)) (a : SpaceModel) (aR : H.R<‖a‖)
    (K : Set H.outside) (KC : IsCompact K) (K₀ : K.Nonempty) :
    ∃ R>0,∃ (v : M→ℝ) (η : ℝ→ℝ) (u : M→ℝ),
      ContMDiff STModel RModel ∞ v∧ContDiff ℝ ∞ η ∧
      (∀ p∈K,(η∘v)=ᶠ[𝓝 (H.flow.eval (-R) p.val)] (fun _=>0) ∧
        (η∘v)=ᶠ[𝓝 (H.flow.eval R p.val)] (fun _=>1)) ∧
      (∀ p,u p=∫ t in (0:ℝ)..1,2*R*η (v (H.flow.eval (-R+2*R*t) p))) ∧
      ContMDiff STModel RModel ∞ u ∧
      ∀ p∈K,actualStationaryRealTangent (mfderiv STModel RModel u p.val (H.T p.val))=1 ∧
        ∀ w : TVec p.val,FutureCausal H.g H.timeDirection p.val w→0<actualStationaryRealTangent (mfderiv STModel RModel u p.val w) := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace SpaceTimeModel M
  obtain ⟨R,R0,U,w,Uo,inTube,ws,future,signs⟩ :=
    H.actualGraph_each_original_compact_stationary_tube_has_its_native_signed_temporal_scalar a aR K KC
  let φ (x : ℝ×H.outside) := H.flow.eval x.1 x.2.val
  have φc : Continuous φ :=
    H.flow_smooth.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  let Tube := φ '' (Icc (-R) R ×ˢ K)
  have Tc : IsCompact Tube := (isCompact_Icc.prod KC).image φc
  have TU : Tube⊆U := by
    rintro _ ⟨⟨t,p⟩,⟨T,P⟩,rfl⟩
    exact inTube p P t T
  obtain ⟨L,LC,_,Ti,LU⟩ := exists_compact_closed_between Tc Uo TU
  obtain ⟨b,bi,bz,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior STModel
    (n:=(⊤ : ENat)) Tc.isClosed Ti
  let v (p : M) := b p*w p
  have vs : ContMDiff STModel RModel ∞ v := by
    intro p
    by_cases P : p∈U
    · exact b.contMDiff.contMDiffAt.mul ((ws p P).contMDiffAt (Uo.mem_nhds P))
    · have Q : p∉L := fun X=>P (LU X)
      have eq : v=ᶠ[𝓝 p](fun _=>0) := by
        filter_upwards [LC.isClosed.isOpen_compl.eventually_mem Q] with q Q'
        change b q*w q=0
        rw [bz q Q',zero_mul]
      exact contMDiffAt_const.congr_of_eventuallyEq eq
  have vSame (p : M) (P : p∈Tube) : v=ᶠ[𝓝 p]w := by
    filter_upwards [bi.filter_mono (nhds_le_nhdsSet P)] with q Q
    change b q*w q=w q
    rw [show b q=1 from Q,one_mul]
  have inT (p : H.outside) (P : p∈K) (t : ℝ) (T : t∈Icc (-R) R) :
      H.flow.eval t p.val∈Tube := ⟨(t,p),⟨T,P⟩,rfl⟩
  let lo := fun p : H.outside=>v (H.flow.eval (-R) p.val)
  let hi := fun p : H.outside=>v (H.flow.eval R p.val)
  have lc : Continuous lo := vs.continuous.comp (φc.comp (continuous_const.prodMk continuous_id))
  have hc : Continuous hi := vs.continuous.comp (φc.comp (continuous_const.prodMk continuous_id))
  have RR : -R≤R := by linarith only [R0]
  have lo0 (p : H.outside) (P : p∈K) : lo p<0 := by
    change v (H.flow.eval (-R) p.val)<0
    rw [(vSame _ (inT p P (-R) ⟨le_rfl,RR⟩)).eq_of_nhds]
    exact (signs p P).1
  have hi0 (p : H.outside) (P : p∈K) : 0<hi p := by
    change 0<v (H.flow.eval R p.val)
    rw [(vSame _ (inT p P R ⟨RR,le_rfl⟩)).eq_of_nhds]
    exact (signs p P).2
  obtain ⟨l,lK,top⟩ := KC.exists_isMaxOn K₀ lc.continuousOn
  obtain ⟨r,rK,bot⟩ := KC.exists_isMinOn K₀ hc.continuousOn
  let d := min (-lo l) (hi r)
  have d0 : 0<d := lt_min (neg_pos.mpr (lo0 l lK)) (hi0 r rK)
  let e := d/2
  have e0 : 0<e := half_pos d0
  have eLow : e< -lo l := (half_lt_self d0).trans_le (min_le_left _ _)
  have eHigh : e<hi r := (half_lt_self d0).trans_le (min_le_right _ _)
  let η (x : ℝ) := Real.smoothTransition ((x+e)/(2*e))
  have ηs : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const (2*e))
  have gap : 0<2*e := by positivity
  have ηm : Monotone η :=
    Real.smoothTransition.monotone.comp (fun _ _ h=>div_le_div_of_nonneg_right (add_le_add h le_rfl) gap.le)
  have η0 (x : ℝ) : 0≤deriv η x := ηm.deriv_nonneg
  have floor (p : H.outside) (P : p∈K) :
      (η∘v)=ᶠ[𝓝 (H.flow.eval (-R) p.val)] (fun _=>0) := by
    have T : lo p≤lo l := top P
    have W : lo p< -e := by linarith only [eLow,T]
    have J : ∀ᶠ y in 𝓝 (H.flow.eval (-R) p.val),v y< -e :=
      vs.continuous.continuousAt.tendsto.eventually (Iio_mem_nhds W)
    filter_upwards [J] with y Y
    exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith only [Y]) gap.le)
  have ceil (p : H.outside) (P : p∈K) :
      (η∘v)=ᶠ[𝓝 (H.flow.eval R p.val)] (fun _=>1) := by
    have T : hi r≤hi p := bot P
    have W : e<hi p := eHigh.trans_le T
    have J : ∀ᶠ y in 𝓝 (H.flow.eval R p.val),e<v y :=
      vs.continuous.continuousAt.tendsto.eventually (Ioi_mem_nhds W)
    filter_upwards [J] with y Y
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ gap).mpr (by linarith only [Y]))
  let A := (Subtype.val : H.outside→M) '' K
  have strict (p : M) (P : p∈A) (t : ℝ) (T : t∈Icc (-R) R)
      (X : TVec (H.flow.eval t p)) (F : FutureCausal H.g H.timeDirection (H.flow.eval t p) X) :
      0<actualStationaryRealTangent (mfderiv STModel RModel v (H.flow.eval t p) X) := by
    obtain ⟨q,Q,rfl⟩ := P
    have J := vSame _ (inT q Q t T)
    rw [J.mfderiv_eq]
    exact future _ (inTube q Q t T) X F
  let u (p : M) := ∫ t in (0:ℝ)..1,2*R*η (v (H.flow.eval (-R+2*R*t) p))
  have pastA (p : M) (P : p∈A) : η (v (H.flow.eval (-R) p))=0 := by
    obtain ⟨q,Q,rfl⟩ := P
    exact (floor q Q).eq_of_nhds
  have futureA (p : M) (P : p∈A) : η (v (H.flow.eval R p))=1 := by
    obtain ⟨q,Q,rfl⟩ := P
    exact (ceil q Q).eq_of_nhds
  obtain ⟨us,read⟩ :=
    H.actualGraph_on_its_true_compact_stationary_tube_the_same_temporal_average_pays_differential_and_unit_generator
      R R0 v vs η ηs η0 A pastA futureA strict
  exact ⟨R,R0,v,η,u,vs,ηs,fun q Q=>⟨floor q Q,ceil q Q⟩,fun _=>rfl,us,
    fun q Q=>read q.val ⟨q,Q,rfl⟩⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.actualGraph_raw_original_compact_lift_supplies_its_own_smooth_average_with_strict_future_jet
