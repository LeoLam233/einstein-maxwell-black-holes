import TOD6_OTHER_END_ACTUAL_FIXED_KID_LIMIT_PAYS_SWEEP_R6
import TOD6_OTHER_END_ACTUAL_SELECTED_COMPARISON_SPHERE_FULL_RECEIPT_R3
import TOD6_OTHER_END_ACTUAL_FAR_MARKED_PLANES_EMPTY_BY_RETURN_R5
import TOD6_OTHER_END_ACTUAL_SPACELIKE_SWEEP_OFF_SELECTED_TUBE_R2
import TOD6_OTHER_END_ACTUAL_THREE_COORDINATE_BOUNDS_CLOSE
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
attribute [local instance] actualPathCoverTopology
namespace ClassificationInput

set_option maxHeartbeats 1000000 in
/-- A spacelike asymptotic translation on the same nonselected original
marking would put the whole visible cut component in a bounded subset
of that marking's Cartesian space. -/
theorem other_end_actual_spacelike_translation_bounds_same_original_site
    (H : ClassificationInput (M:=M) (S:=S))
    (E : OriginalAsymptoticEnd H.g H.timeDirection H.cut.inclusion)
    (x₀ : H.outside) (hx₀ : x₀ ∈ H.cutInExterior) (s : ℝ)
    (hDis : Disjoint (endTail E.ι E.R₀) (endTail H.selectedEnd.ι s))
    (Tlim : Ix4 → ℝ) (R C : ℝ) (hC : 0 < C)
    (hRate : ∀ x : SpaceModel, R ≤ ‖x‖ → ‖(H.arbitraryOriginalKIDEnd E).normOriginalKIDValueVec x-Tlim‖ ≤
      C*‖x‖^(-E.exponent))
    (hSp : |(-Tlim 0)| < ‖(WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ) : SpaceModel)‖) :
    ∃ C : ℝ, ∀ u : SpaceModel, E.R₀ < ‖u‖ →
      (∃ p ∈ H.cutComponent x₀, p.val = E.ι u) → ‖u‖ ≤ C := by
  let A := {u : SpaceModel | E.R₀ < ‖u‖ ∧ ∃ p ∈ H.cutComponent x₀, p.val = E.ι u}
  let Q := H.arbitraryOriginalKIDEnd E
  let Ylim : SpaceModel := WithLp.toLp 2 (fun i : Ix3 => Tlim i.succ)
  obtain ⟨v,L,hV,hL⟩ := other_end_spacelike_translation_produces_three_actual_plane_families
    Ylim (-Tlim 0) hSp
  obtain ⟨r,hrs,hr,hBc,hBne,hBcut,hBTail,hGood,hTube⟩ := H.other_end_actual_selected_comparison_sphere_full_receipt s
  let B := range (H.actualSphereChart hr)
  have hBdis (u : SpaceModel) (hu : E.R₀ < ‖u‖) (q : H.outside) (hq : q ∈ B) (he : q.val = E.ι u) : False := by
    obtain ⟨a,rfl⟩ := hq
    have hA : (H.actualSphereChart hr a).val ∈ endTail E.ι E.R₀ := ⟨u,hu,he.symm⟩
    have hZ : (H.actualSphereChart hr a).val ∈ endTail H.selectedEnd.ι s := by
      refine ⟨r • a.val,?_,(H.actualSphereChart_val hr a).symm⟩
      change s < ‖r • a.val‖
      rw [H.actualSphereRadius_eq hr]
      exact hrs
    exact Set.disjoint_left.mp hDis hA hZ
  obtain ⟨x,hx⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  have hb (i : Fin 3) : ∃ C : ℝ, ∀ u ∈ A, |L u i| ≤ C := by
    let P := innerSL ℝ (v i)
    have hv : v i ≠ 0 := by
      intro he
      have h := hV i
      rw [he,norm_zero,mul_zero,inner_zero_right] at h
      exact (lt_irrefl 0) h
    have hP : P ≠ 0 := by
      intro h
      have h0 := DFunLike.congr_fun h (v i)
      change inner ℝ (v i) (v i) = 0 at h0
      rw [real_inner_self_eq_norm_sq] at h0
      have hp := norm_pos_iff.mpr hv
      nlinarith [mul_pos hp hp]
    obtain ⟨R₁,_,hSweep⟩ := Q.other_end_actual_fixed_covector_from_translation_pays_uniform_far_sweep
      Tlim R C hC hRate (v i) hv (hV i)
    obtain ⟨C₁,hC₁⟩ := H.other_end_actual_far_marked_planes_are_empty_by_return_minimum x₀ E x₀ hx₀
      x hx hr B hBc hBne hBTail hBcut rfl hGood hTube P hP 0 R₁
      (fun u hu ⟨q,hq,he⟩ => (hBdis u hu q hq he).elim) (by
        intro p u hu hFar he _
        have hp₀ := hSweep p u hFar he
        obtain ⟨hc,hc₀,_⟩ := H.other_end_actual_native_marked_plane_smooth_written E u hu P
        simp only [he] at hc hc₀
        have hSp' := H.other_end_actual_positive_written_sweep_reads_spacelike_Killing p P _ 0 hc hc₀ hp₀
        exact ⟨p.property.2,H.other_end_actual_spacelike_Killing_outside_selected_tube p hSp',hp₀⟩)
    exact ⟨C₁,fun u ⟨hu,p,hp,he⟩ => by rw [hL]; exact hC₁ p u hp hu he.symm⟩
  obtain ⟨C₁,hC₁⟩ := other_end_actual_three_coordinate_bounds_close_radial_cutoff A L hb
  exact ⟨C₁,fun u hu hp => hC₁ u ⟨hu,hp⟩⟩

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_actual_spacelike_translation_bounds_same_original_site
