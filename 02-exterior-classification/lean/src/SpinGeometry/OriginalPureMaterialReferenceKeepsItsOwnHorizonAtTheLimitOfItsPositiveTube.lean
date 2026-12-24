import C30RSeatEndsTheActualZeroTimeOrdinaryReferenceIsOnItsOwnPhysicalHorizonAndTheOriginalStationaryFieldIsTangentInTheSameGenuineFourDimensionalTubeR3
import TOD6_OTHER_END_ACTUAL_EVERY_ORIGINAL_RADIAL_EXPONENTIAL_WITH_ANY_INITIAL_PHYSICAL_VECTOR_TENDS_TO_ITS_LAUNCH_POINT_R2

/-! After the counted material packet has fixed its original V and
normal N, do not select another tube to read the zero face. The
same positive exponential has the same stationary action at zero.
Every material point is a bounded translate of an original visible
mark; the continuation stays on the actual same ordinary side. -/
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

variable {M S Ω:Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [TopologicalSpace Ω] [ChartedSpace (ℝ×ℝ) Ω] [CompactSpace Ω]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [IsManifold 𝓘(ℝ,ℝ×ℝ) ∞ Ω]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

local notation "K" => RModel.prod 𝓘(ℝ,ℝ×ℝ)

theorem the_fixed_pure_material_exponential_recovers_the_actual_ordinary_horizon_and_original_stationary_tangent_at_its_own_zero_radius
    (H:ClassificationInput (M:=M) (S:=S)) (up:Bool) (P:StationaryFlow Ω)
    (q:Ω→M) (u:Ω→ℝ) (V:ℝ×Ω→M) (N:(w:ℝ×Ω)→TVec (V w))
    (old:∀y,V (u y,y)=q y)
    (mark:∀y,q y∈(if up then H.Hplus else H.Hminus))
    (us:Continuous u)
    (ps:ContMDiff K 𝓘(ℝ,ℝ×ℝ) ∞ (fun w:ℝ×Ω=>P.eval w.1 w.2))
    (vs:ContMDiff K STModel ∞ V) (ε:ℝ) (ep:0<ε):
    let Q:=if up then H else H.horizonTimeReverse
    let J:=fun z:ℝ×(ℝ×Ω)=>Q.actualExpBase (V z.2,z.1 • N z.2)
    (∀r∈Ioo (0:ℝ) ε,∀w,J (r,w)∈H.outside) →
    (∀r∈Ioo (0:ℝ) ε,∀s w,J (r,(w.1+s,P.eval s w.2))=
      H.flow.eval (orientedStationaryTime up s) (J (r,w))) →
    (∀w,J (0,w)=V w) ∧
    (∀s w,V (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (V w)) ∧
    ∀w,V w∈Q.Hplus ∧ V w∈closure H.outside ∧
      ∃ a:TangentSpace K w,mfderiv K STModel V w a=H.T (V w):=by
  intro Q J inside eqv
  have rf : ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ), r∈Ioo (0:ℝ) ε := Ioo_mem_nhdsGT ep
  have toV(w:ℝ×Ω):Tendsto (fun r:ℝ=>J (r,w)) (𝓝[>] (0:ℝ)) (𝓝 (V w)):=
    (Q.other_end_actual_canonical_exponential_along_every_physical_vector_tends_to_its_true_base (V w) (N w)).mono_left nhdsWithin_le_nhds
  have zero(w:ℝ×Ω):J (0,w)=V w:=by
    change Q.actualExpBase (V w,(0:ℝ) • N w)=V w
    rw [zero_smul]
    exact congrArg Prod.fst (Q.actualExpPhase_zero_launch _)
  have move(s:ℝ)(w:ℝ×Ω):V (w.1+s,P.eval s w.2)=H.flow.eval (orientedStationaryTime up s) (V w):=by
    let t:=orientedStationaryTime up s
    have iso : Continuous (H.flow.eval t) :=
      H.flow_smooth.continuous.comp (continuous_const.prodMk continuous_id)
    have right:Tendsto (fun r:ℝ=>H.flow.eval t (J (r,w))) (𝓝[>] (0:ℝ)) (𝓝 (H.flow.eval t (V w))) :=
      iso.continuousAt.tendsto.comp (toV w)
    have germ:(fun r:ℝ=>J (r,(w.1+s,P.eval s w.2)))=ᶠ[𝓝[>] (0:ℝ)]
        (fun r:ℝ=>H.flow.eval t (J (r,w))) := rf.mono (fun r hr=>eqv r hr s w)
    exact tendsto_nhds_unique ((toV (w.1+s,P.eval s w.2)).congr' germ) right
  have tangent:=the_original_stationary_vector_is_in_the_true_material_tangent_image H up P V ps vs move
  obtain ⟨B,hB⟩:=(isCompact_range us).isBounded.exists_norm_le
  have bound(y:Ω):|u y|≤B:=by simpa only [Real.norm_eq_abs] using hB (u y) ⟨y,rfl⟩
  have ord(y:Ω):q y∈Q.Hplus:=by
    have p:=mark y
    cases up
    · exact ⟨H.horizonTimeReverse_future_horizon.symm ▸ p.1,H.horizonTimeReverse_chronoFuture.symm ▸ p.2⟩
    · exact p
  refine ⟨zero,move,fun w=>⟨?_,?_,tangent w⟩⟩
  · let y:=fun s:ℝ=>P.eval (-s) w.2
    let f:=fun s:ℝ=>u (y s)+s
    have cy:Continuous y:=ps.continuous.comp (continuous_neg.prodMk continuous_const)
    have cf:Continuous f:=(us.comp cy).add continuous_id
    have B0:0≤B:=(abs_nonneg (u w.2)).trans (bound w.2)
    have lo:f (w.1-B)≤w.1:=by
      change u (y (w.1-B))+(w.1-B)≤w.1
      linarith only [(le_abs_self _).trans (bound (y (w.1-B)))]
    have hi:w.1≤f (w.1+B):=by
      change w.1≤u (y (w.1+B))+(w.1+B)
      linarith only [(abs_le.mp (bound (y (w.1+B)))).1]
    obtain ⟨s,_,ft⟩:=intermediate_value_Icc (a:=w.1-B) (b:=w.1+B) (by linarith) cf.continuousOn ⟨lo,hi⟩
    have hours:u (y s)+s=w.1:=ft
    have same:P.eval s (y s)=w.2:=by
      change P.eval s (P.eval (-s) w.2)=w.2
      rw [←P.add,add_neg_cancel,P.zero]
    have event:V w=H.flow.eval (orientedStationaryTime up s) (q (y s)):=by
      have physical:=move s (u (y s),y s)
      simpa only [hours,same,old,Prod.mk.eta] using physical
    let t:=orientedStationaryTime up s
    have act:Q.flow.eval s=H.flow.eval t:=by cases up <;> rfl
    have oi:=ord (y s)
    have stayed:Q.flow.eval s (q (y s))∈Q.Hplus:=
      ⟨Q.actual_Hplus_closed_stationary s oi.1,
      show q (y s)∈(Q.flow.eval s) ⁻¹' chronoFuture Q.g Q.timeDirection Q.saturatedEnd from
        (Q.actual_chronoFuture_saturatedEnd_stationary_preimage s).symm ▸ oi.2⟩
    rw [event]
    exact act ▸ stayed
  · exact mem_closure_of_tendsto (toV w) (rf.mono (fun r hr=>inside r hr w))

#print axioms the_fixed_pure_material_exponential_recovers_the_actual_ordinary_horizon_and_original_stationary_tangent_at_its_own_zero_radius
end
end EMClassification.C30RSeatEnds
