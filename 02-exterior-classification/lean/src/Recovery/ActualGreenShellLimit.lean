import integration_tod3.RecoveryActualGreenRadialAverage
import Mathlib.Topology.UniformSpace.HeineCantor

/-! No standalone angular integrability assumption is hidden in
the limit of real radial tests. Compactness of the actual round
sphere and continuity of the same physical density on a radial
slab give it, plus uniform convergence to the true face. -/
namespace EMClassification.Tod3.Recovery
open Set Filter MeasureTheory Metric Function Tod4
open scoped Topology ContDiff
noncomputable section

theorem actual_MP_radial_restriction_continuous
    (Q : ℝ→GraphUnitSphere→ℝ) (A B : ℝ)
    (qc : ContinuousOn (fun p : ℝ×GraphUnitSphere=>Q p.1 p.2) (Icc A B ×ˢ univ))
    (a : GraphUnitSphere) :
    ContinuousOn (fun r=>Q r a) (Icc A B) :=
  qc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hr=>⟨hr,trivial⟩)

theorem actual_MP_radial_average_angular_continuity
    (Q : ℝ→GraphUnitSphere→ℝ) (u v : ℝ) (u0 : 0<u) (uv : u<v)
    (qc : ContinuousOn (fun p : ℝ×GraphUnitSphere=>Q p.1 p.2) (Icc u v ×ˢ univ)) :
    Continuous (fun a=>actualMPRadialAverage u v (fun r=>Q r a)) := by
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have K : IsCompact (Icc u v ×ˢ (univ : Set GraphUnitSphere)) := isCompact_Icc.prod isCompact_univ
  have U := K.uniformContinuousOn_of_continuous qc
  rw [continuous_iff_continuousAt]
  intro a
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,d0,hδ⟩ := Metric.uniformContinuousOn_iff.mp U (ε/2) (by linarith)
  refine ⟨δ,d0,?_⟩
  intro b hb
  have hC (r : ℝ) (hr : r∈Icc u v) : |Q r b-Q r a|≤ε/2 := by
    have h := hδ (r,b) ⟨hr,trivial⟩ (r,a) ⟨hr,trivial⟩ (by rw [dist_prod_same_left]; exact hb)
    exact (show |Q r b-Q r a|<ε/2 from h).le
  have ra := actual_MP_radial_restriction_continuous Q u v qc a
  have rb := actual_MP_radial_restriction_continuous Q u v qc b
  have P := actual_MP_radial_average_price u v u0 uv (fun r=>Q r b-Q r a) 0 (ε/2)
    (rb.sub ra) (fun r hr=>by simpa only [sub_zero] using hC r hr)
  have I (x : GraphUnitSphere) (c : ContinuousOn (fun r=>Q r x) (Icc u v)) :
      IntegrableOn (fun r=>deriv (actualMPRadialRise u v) r*Q r x) (Ioi (0:ℝ)) :=
    (actual_MP_radial_average_integrable u v u0 uv _ c).integrableOn
  have e : actualMPRadialAverage u v (fun r=>Q r b-Q r a)=
      actualMPRadialAverage u v (fun r=>Q r b)-actualMPRadialAverage u v (fun r=>Q r a) := by
    unfold actualMPRadialAverage
    simp_rw [mul_sub]
    exact integral_sub (I b rb) (I a ra)
  rw [e,sub_zero] at P
  exact (show dist (actualMPRadialAverage u v (fun r=>Q r b))
    (actualMPRadialAverage u v (fun r=>Q r a))≤ε/2 from P).trans_lt (by linarith)

theorem actual_MP_spherical_shell_limit_from_same_density
    (Q : ℝ→GraphUnitSphere→ℝ) (A B R : ℝ) (Rpos : R∈Icc A B)
    (qc : ContinuousOn (fun p : ℝ×GraphUnitSphere=>Q p.1 p.2) (Icc A B ×ˢ univ)) :
    ∀ ε>0,∃ δ>0,∀ u v,0<u→u<v→A≤u→v≤B→
      (∀ r∈Icc u v,dist r R<δ) →
      |(∫ a : GraphUnitSphere,actualMPRadialAverage u v (fun r=>Q r a)
        ∂(volume : Measure SpaceModel).toSphere)-
        ∫ a : GraphUnitSphere,Q R a ∂(volume : Measure SpaceModel).toSphere|<ε := by
  let _ : CompactSpace GraphUnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let μ := (volume : Measure SpaceModel).toSphere
  have K : IsCompact (Icc A B ×ˢ (univ : Set GraphUnitSphere)) := isCompact_Icc.prod isCompact_univ
  have U := K.uniformContinuousOn_of_continuous qc
  let Area := 4*Real.pi
  have ap : 0<Area := mul_pos (by norm_num) Real.pi_pos
  intro ε e0
  let c := ε/(2*Area)
  have c0 : 0<c := div_pos e0 (mul_pos (by norm_num) ap)
  obtain ⟨δ,d0,hδ⟩ := Metric.uniformContinuousOn_iff.mp U c c0
  refine ⟨δ,d0,?_⟩
  intro u v u0 uv hA hB hd
  have sub : Icc u v⊆Icc A B := fun _ h=>⟨hA.trans h.1,h.2.trans hB⟩
  have qc' := qc.mono (Set.prod_mono sub (Subset.rfl : (univ : Set GraphUnitSphere)⊆univ))
  have cv := actual_MP_radial_average_angular_continuity Q u v u0 uv qc'
  have fC : Continuous (fun a=>Q R a) := by
    rw [←continuousOn_univ]
    exact qc.comp ((continuous_const.prodMk continuous_id).continuousOn)
      (fun _ _=>⟨Rpos,trivial⟩)
  have FI : Integrable (fun a=>Q R a) μ := fC.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have GI : Integrable (fun a=>actualMPRadialAverage u v (fun r=>Q r a)) μ :=
    cv.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  have b (r : ℝ) (hr : r∈Icc u v) (a : GraphUnitSphere) : |Q r a-Q R a|≤c := by
    have h := hδ (r,a) ⟨sub hr,trivial⟩ (R,a) ⟨Rpos,trivial⟩
      (by rw [dist_prod_same_right]; exact hd r hr)
    exact (show |Q r a-Q R a|<c from h).le
  refine (actual_MP_normal_sphere_average_error u v u0 uv Q _ c
    (actual_MP_radial_restriction_continuous Q u v qc') FI GI b).trans_lt ?_
  change Area*c<ε
  have e : Area*c=ε/2 := by unfold c; field_simp [ne_of_gt ap]
  rw [e]
  linarith

#print axioms actual_MP_radial_average_angular_continuity
#print axioms actual_MP_spherical_shell_limit_from_same_density
end
end EMClassification.Tod3.Recovery
