import C30RSeatEndsAReceivingPhysicalGaussianChartOnlyNeedsTheActualSmallRadiusAndItsOwnLocalPhaseIntervalToControlAllJetsOfTheSameMetricAndFaradayTensorInTheTrueMovingAngleR2
import C30RSeatEndsTheActualMetricAndFaradayPullbacksOnOneGenuineFixedAnnulusKeepTheirFullLinearJetErrorThroughAnArbitrarilyChangingBoundedRepresentativeOfTheTrueMaterialPhaseR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix WedgeEdge Tod4 Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "X₄" => SpaceTimeModel

/-- Control actual functions on a genuine receiving phase box. The choice of
the bounded logarithmic phase need not be continuous in the small parameter. -/
theorem a_bounded_phase_recut_of_the_same_true_material_annulus_preserves_a_scalar_all_order_linear_remainder_on_its_actual_compact_foot
 (Ψ:ℝ×X₄→X₄)(O:Set (ℝ×X₄))(U V K L:Set X₄)(J:Set ℝ)(oo:IsOpen O)(uo:IsOpen U)(vo:IsOpen V)(ku:K⊆U)
 (jc:IsCompact J)(jn:J.Nonempty)(kc:IsCompact K)(ju:J×ˢU⊆O)(sp:ContDiffOn ℝ ∞ Ψ O)
 (phase:ℝ→ℝ)(η:ℝ)(pp:0<η)
 (inside:∀s∈J,MapsTo (fun z:X₄=>Ψ (s,z)) U V)(rangeK:∀s∈J,MapsTo (fun z:X₄=>Ψ (s,z)) K L)
 (u:ℝ→X₄→ℝ)(us:∀ε∈Ioo (0:ℝ) η,ContDiffOn ℝ ∞ (u ε) V)
 (rate:∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈L,|gncActualOrdinaryWord I (u ε) z|≤B*ε):
 ∀I:List Ix4,∃B≥0,∀ε∈Ioo (0:ℝ) η,phase ε∈J→∀z∈K,
   |gncActualOrdinaryWord I (fun w=>u ε (Ψ (phase ε,w))) z|≤B*ε:=by
 classical
 obtain ⟨s₀,sJ⟩:=jn
 let a:=fun ξ:ℝ=>if phase (ξ*η)∈J then phase (ξ*η) else s₀
 have aJ:(∀ξ∈Ioo (0:ℝ) 1,a ξ∈J):=by intro ξ _;dsimp [a];split <;>assumption
 have small{ξ:ℝ}(h:ξ∈Ioo (0:ℝ) 1):ξ*η∈Ioo (0:ℝ) η:=
   ⟨mul_pos h.1 pp,by simpa only [one_mul] using mul_lt_mul_of_pos_right h.2 pp⟩
 let v:=fun ξ:ℝ=>u (ξ*η)
 have vr:ActualNHLinearNativeWordError L v:=by
   intro I;obtain ⟨B,bp,use⟩:=rate I
   exact ⟨B*η,mul_nonneg bp pp.le,fun ξ hξ z hz=>(use _ (small hξ) z hz).trans_eq (by ring)⟩
 let F:=fun ξ:ℝ=>fun w:X₄=>Ψ (a ξ,w)
 have ppair:=the_true_four_spatial_chart_columns_of_a_compact_material_phase_family_have_uniform_native_words_at_every_actual_dilation
   Ψ O U K J oo uo ku jc kc ju sp a aJ
 let one:ℝ→X₄→ℝ:=fun _ _=>1
 have oneR:ActualNHPricedNativeWordError K (fun _=>1) one:=
   actualNH_compact_representatives_of_the_original_phase_family_pay_uniform_native_words O oo J K jc kc
      (fun q h=>ju ⟨h.1,ku h.2⟩) (fun _:ℝ×X₄=>(1:ℝ)) contDiffOn_const a aJ
 have h:=the_same_linear_error_of_all_physical_gaussian_words_survives_uniform_material_angular_recuts_of_a_scaled_annulus
   F U V K L uo vo ku (fun ξ hξ=>inside _ (aJ ξ hξ)) (fun ξ hξ=>rangeK _ (aJ ξ hξ))
   ppair.1 ppair.2 one v (fun _ _=>contDiffOn_const) oneR (fun ξ hξ=>us _ (small hξ)) vr
 intro I;obtain ⟨B,bp,use⟩:=h I
 refine ⟨B/η,div_nonneg bp pp.le,?_⟩
 intro ε ep hit z hz
 let ξ:=ε/η
 have eq:ξ*η=ε:=div_mul_cancel₀ ε pp.ne'
 have eξ:ξ∈Ioo (0:ℝ) 1:=⟨div_pos ep.1 pp,(div_lt_one pp).mpr ep.2⟩
 have eqA:a ξ=phase ε:=by simp only [a,eq,if_pos hit]
 have est:=use ξ eξ z hz
 have same:one ξ*(v ξ∘F ξ)=(fun w:X₄=>u ε (Ψ (phase ε,w))):=by funext w;change 1*u (ξ*η) (Ψ (a ξ,w))=_;rw [eq,eqA,one_mul]
 change |gncActualOrdinaryWord I (one ξ * (v ξ ∘ F ξ)) z|≤B*ξ at est
 rw [same] at est
 exact est.trans_eq (by dsimp only [ξ];ring)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_bounded_phase_recut_of_the_same_true_material_annulus_preserves_a_scalar_all_order_linear_remainder_on_its_actual_compact_foot
