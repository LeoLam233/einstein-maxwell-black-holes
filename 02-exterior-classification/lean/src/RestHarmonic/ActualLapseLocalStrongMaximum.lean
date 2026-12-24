import integration_tod3.RestActualLapseTopLevelGeometry
import integration_tod3.RestActualLapseAnnularContact
import integration_tod3.RestActualLapseLocalEllipticBudget

/-! Strong local maximum propagation for the true written original
maximal lapse. All comparison coefficients only need to be defined
and positive on the physical chart; no extension of ellipticity
across the chart boundary is required. -/
namespace EMClassification.Tod3.RestHarmonic
open Set Filter Metric Function Tod4 SpinClifford Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false

theorem rest_mass_actual_written_elliptic_lapse_top_level_is_a_germ
    (A : SpaceModel→Matrix Ix3 Ix3 ℝ) (b : SpaceModel→Ix3→ℝ)
    (u : SpaceModel→ℝ) {O : Set SpaceModel} (o : IsOpen O) {p : SpaceModel} (hp : p∈O)
    (c : ℝ) (touch : u p=c) (B : ∀ z∈O,u z≤c)
    (UC : ContDiffOn ℝ ∞ u O)
    (AC : ∀ i j,ContinuousAt (fun z=>A z i j) p)
    (BC : ∀ i,ContinuousAt (fun z=>b z i) p)
    (AS : ∀ z∈O,∀ i j,A z i j=A z j i)
    (AP : ∀ z∈O,∀ v : Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (A z) v)
    (sub : ∀ z∈O,0≤restMassLapseWrittenOperator A b u z) :
    ∀ᶠ z in 𝓝 p,u z=c := by
  by_contra nt
  obtain ⟨r,r0,rb⟩ := Metric.isOpen_iff.mp o p hp
  obtain ⟨t,k,D,t0,k0,quad,price⟩ :=
    rest_mass_actual_lapse_coefficients_pay_local_uniform_ellipticity_and_drift A b p AC BC (AP p hp)
  let s := min r t
  have s0 : 0<s := lt_min r0 t0
  have sb (z : SpaceModel) (hz : z∈Metric.ball p s) : z∈O :=
    rb (Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_left r t)))
  have st (z : SpaceModel) (hz : z∈Metric.ball p s) : z∈Metric.ball p t :=
    Metric.mem_ball.mpr ((Metric.mem_ball.mp hz).trans_le (min_le_right r t))
  obtain ⟨y,x,R,δ,R0,δ0,ys,_,apart,closed,localM,hit,out,inside⟩ :=
    rest_mass_actual_lapse_top_level_selects_contact_annulus u p s c s0 (UC.continuousOn.mono sb)
      (fun z hz=>B z (sb z hz)) touch nt
  have bs (z : SpaceModel) (hz : z∈restMassLapseAnnulus y R) : z∈Metric.ball p s := by
    apply closed z
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact hz.2
  let q := 2*k*(R/2)^2
  have q0 : 0<q := by unfold q; positivity
  let a := (|D|+1)/q
  have a0 : 0<a := by unfold a; positivity
  have Q : 2*a*k*(R/2)^2=|D|+1 := by
    have F := div_mul_cancel₀ (|D|+1) q0.ne'
    change a*q=|D|+1 at F
    unfold q at F
    rw [←F]
    ring
  have Pr : D<2*a*k*(R/2)^2 := by
    rw [Q]
    exact (le_abs_self D).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  exact rest_mass_actual_lapse_positive_annular_contact_excluded A b u y x R a k D c δ
    R0 a0 k0 δ0 apart localM hit (fun z hz=>
      (UC z (sb z (bs z hz))).contDiffAt (o.mem_nhds (sb z (bs z hz))))
    (fun z hz=>sub z (sb z (bs z hz))) (fun z hz=>AS z (sb z (bs z hz)))
    (fun z hz=>AP z (sb z (bs z hz))) Pr
    (fun z hz=>quad z (st z (bs z hz)) (z-y))
    (fun z hz=>price z (st z (bs z hz)) y (st y ys)) out inside

#print axioms rest_mass_actual_written_elliptic_lapse_top_level_is_a_germ
end
end EMClassification.Tod3.RestHarmonic
