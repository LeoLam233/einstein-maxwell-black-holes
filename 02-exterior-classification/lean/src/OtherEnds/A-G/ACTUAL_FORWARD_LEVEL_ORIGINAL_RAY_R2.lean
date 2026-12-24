import TOD6_OTHER_END_ACTUAL_FORWARD_ARRIVAL_CORE_R2
import RAY_ACTUAL_BOUNDARY_REACH_LABEL
import Mathlib.Tactic.Ring
open Set Filter Function Metric
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

/-- At an actual first-arrival level the original point lies on the
same physical sphere front, even if the normal endpoint is critical.
An initially acausal cut outside the original tube supplies hRegion. -/
theorem ClassificationInput.other_end_forward_arrival_level_gives_original_sphere_ray
    (H : ClassificationInput (M:=M) (S:=S)) (x₀ : H.outside)
    (x : SpaceModel) (hx : H.R < ‖x‖) {R : ℝ} (hR : H.R < R)
    (a₀ : ActualEndUnitSphere) (p : H.outside) (t : ℝ)
    (hRegion : p.val ∈ H.rayRegion R)
    (ht : H.otherEndActualForwardArrival (range (H.actualSphereChart hR)) p = t) :
    ∃ E : H.ActualSphereRay x₀ hR, H.coverPoint x₀ E.start = p.val ∧ E.time = t := by
  let B : Set H.outside := range (H.actualSphereChart hR)
  have hB : IsCompact B := by
    change IsCompact (range (H.actualSphereChart hR))
    rw [H.actualSphereChart_range hR]
    exact (H.actualFixedEndSphere_compact hR).1
  have hT : ∀ q ∈ B, q.val ∈ endTail H.selectedEnd.ι H.R := by
    rintro _ ⟨a,rfl⟩
    exact ⟨R • a.val,by change H.R < ‖R • a.val‖; rw [H.actualSphereRadius_eq hR]; exact hR,(H.actualSphereChart_val hR a).symm⟩
  obtain ⟨_,h⟩ := H.other_end_actual_forward_arrival_continuous_and_attained x hx B hB
    ⟨H.actualSphereChart hR a₀,mem_range_self a₀⟩ hT
  obtain ⟨q,hq,hqC⟩ := (h t p).2.mp ht.le
  obtain ⟨a,ha⟩ := hq
  have haC : CausalIn H.g H.timeDirection H.outside p (H.sphereAt hR t a) := by
    rw [← ha] at hqC
    exact hqC
  have hNP : p.val ∉ H.spherePast hR t := by
    rintro ⟨_,⟨_,⟨a',rfl⟩,rfl⟩,hchrono⟩
    have hlt := (h t p).1.mpr ⟨H.actualSphereChart hR a',mem_range_self a',hchrono⟩
    rw [ht] at hlt
    exact (lt_irrefl t) hlt
  have hCl : p.val ∈ closure (H.spherePast hR t) := by
    apply mem_closure_iff_nhds.mpr
    intro U hU
    let F := fun s : ℝ => H.flow.eval s p.val
    have hF : Continuous F := continuous_subtype_val.comp
      ((continuous_snd.comp H.actualOrbitActionMap_continuous).comp (continuous_id.prodMk continuous_const))
    have hN : F ⁻¹' U ∈ 𝓝 (0:ℝ) :=
      hF.continuousAt.tendsto (by simpa only [F,H.flow.zero] using hU)
    obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hN
    have hδ : 0 < r/2 := half_pos hr
    have ht' : H.otherEndActualForwardArrival B p < t+r/2 := by
      rw [ht]
      linarith
    obtain ⟨q',hq',h'⟩ := (h (t+r/2) p).1.mp ht'
    obtain ⟨a',rfl⟩ := hq'
    have hpast := H.stationary_chronological (-(r/2)) h'
    rw [← H.flow.add,show -(r/2)+(t+r/2)=t by ring] at hpast
    have hRmem : -(r/2) ∈ ball (0:ℝ) r := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_pos hδ]
      exact half_lt_self hr
    exact ⟨F (-(r/2)),hBall hRmem,_,⟨_,⟨a',rfl⟩,rfl⟩,hpast⟩
  have hSheet : p.val ∈ H.raySheet hR t := ⟨hRegion,hCl,fun h => hNP (interior_subset h)⟩
  obtain ⟨E,hE,htE,_⟩ := ClassificationInput.actualSphereRay_of_boundary_reach (H:=H) x₀ hSheet a haC
  exact ⟨E,hE,htE⟩

end
end EMClassification
#print axioms EMClassification.ClassificationInput.other_end_forward_arrival_level_gives_original_sphere_ray