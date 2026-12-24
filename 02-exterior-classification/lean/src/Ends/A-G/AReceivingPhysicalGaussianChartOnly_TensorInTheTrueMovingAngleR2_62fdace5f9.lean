import C30RSeatEndsTheActualMetricAndFaradayPullbacksOnOneGenuineFixedAnnulusKeepTheirFullLinearJetErrorThroughAnArbitrarilyChangingBoundedRepresentativeOfTheTrueMaterialPhaseR2
namespace EMClassification.C30RSeatEnds
open Set Filter Function Topology Matrix WedgeEdge Tod4 Tod3.StationaryPrimitive Tod3.StationaryRicci Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
local notation "X₄" => SpaceTimeModel

/-- A local receiving chart is only usable for the phase and radial
range in which the real material ray is inside it. No smoothness or
global landing of the choice ε ↦ phase(ε) is used. -/
theorem a_true_local_receiving_phase_box_preserves_the_full_covariant_tensor_price_at_the_original_small_parameter_whenever_that_box_is_visited
 (Ψ:ℝ×X₄→X₄)(O:Set (ℝ×X₄))(U V K L:Set X₄)(J:Set ℝ)(oo:IsOpen O)(uo:IsOpen U)(vo:IsOpen V)(ku:K⊆U)
 (jc:IsCompact J)(jn:J.Nonempty)(kc:IsCompact K)(ju:J×ˢU⊆O)(sp:ContDiffOn ℝ ∞ Ψ O)
 (phase:ℝ→ℝ)(η:ℝ)(pp:0<η)
 (inside:∀s∈J,MapsTo (fun z:X₄=>Ψ (s,z)) U V)(rangeK:∀s∈J,MapsTo (fun z:X₄=>Ψ (s,z)) K L)
 (g:ℝ→Cov2)(h:Cov2)(gS:∀i j ε,ε∈Ioo (0:ℝ) η→ContDiffOn ℝ ∞ (fun z=>g ε z i j) V)
 (hS:∀i j,ContDiffOn ℝ ∞ (fun z=>h z i j) V)
 (rate:∀i j (I:List Ix4),∃B≥0,∀ε∈Ioo (0:ℝ) η,∀z∈L,
   |gncActualOrdinaryWord I (fun z=>g ε z i j-h z i j) z|≤B*ε):
 let F:=fun ε:ℝ=>fun z:X₄=>Ψ (phase ε,z)
 ∀i j (I:List Ix4),∃B≥0,∀ε∈Ioo (0:ℝ) η,phase ε∈J→∀z∈K,
 |gncActualOrdinaryWord I (fun z=>actualCoordinatePull (F ε) (g ε) z i j-actualCoordinatePull (F ε) h z i j) z|≤B*ε:=by
 classical
 intro F i j I
 obtain ⟨s₀,sJ⟩:=jn
 let a:=fun ξ:ℝ=>if phase (ξ*η)∈J then phase (ξ*η) else s₀
 have aJ:(∀ξ∈Ioo (0:ℝ) 1,a ξ∈J):=by intro ξ _;dsimp [a];split <;>assumption
 have small{ξ:ℝ}(b:ξ∈Ioo (0:ℝ) 1):ξ*η∈Ioo (0:ℝ) η:=
   ⟨mul_pos b.1 pp,by simpa only [one_mul] using mul_lt_mul_of_pos_right b.2 pp⟩
 let G:=fun ξ:ℝ=>g (ξ*η)
 have R(i j:Ix4):ActualNHLinearNativeWordError L (fun ξ z=>G ξ z i j-h z i j):=by
   intro F
   obtain ⟨B,Bp,hr⟩:=rate i j F
   refine ⟨B*η,mul_nonneg Bp pp.le,?_⟩
   intro ξ hξ z hz
   exact (hr _ (small hξ) z hz).trans_eq (by ring)
 have P:=the_true_covariant_metric_or_faraday_tensor_on_a_rescaled_material_annulus_keeps_linear_error_in_every_jet_under_a_compactly_parameterized_angular_recut
     Ψ O U V K L J oo uo vo ku jc kc ju sp a aJ inside rangeK G h (fun i j ξ hξ=>gS i j _ (small hξ)) hS R i j I
 obtain ⟨B,bP,bd⟩:=P
 refine ⟨B/η,div_nonneg bP pp.le,?_⟩
 intro ε ep hit z hz
 let ξ:=ε/η
 have eq:ξ*η=ε:=div_mul_cancel₀ ε pp.ne'
 have eξ:ξ∈Ioo (0:ℝ) 1:=⟨div_pos ep.1 pp,(div_lt_one pp).mpr ep.2⟩
 have eqA:a ξ=phase ε:=by simp only [a,eq,if_pos hit]
 have pr:=bd ξ eξ z hz
 change |gncActualOrdinaryWord I (fun z=>actualCoordinatePull (fun w:X₄=>Ψ (a ξ,w)) (g (ξ*η)) z i j-actualCoordinatePull (fun w:X₄=>Ψ (a ξ,w)) h z i j) z|≤B*ξ at pr
 rw [eqA,eq] at pr
 exact pr.trans_eq (by dsimp only [ξ];ring)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.a_true_local_receiving_phase_box_preserves_the_full_covariant_tensor_price_at_the_original_small_parameter_whenever_that_box_is_visited
