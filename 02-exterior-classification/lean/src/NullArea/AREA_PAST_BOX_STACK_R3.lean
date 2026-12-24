import NULL_AREA_LOCAL_PAST_BOX_R2
import NULL_AREA_BOX_CONE_R3

open Set Filter Function Metric
open scoped Topology
namespace EMClassification

variable {X : Type*} [MetricSpace X]

/-- Around a genuine boundary point, past-cone inclusion supplies a
common bottom slice inside the past and a common top slice outside the
past. The bottom slice is obtained from the actual closure condition. -/
theorem localPastBox_boundary_stack {Q : Set (ℝ × X)} (ho : IsOpen Q)
    {x₀ : X} (hp : ((0:ℝ),x₀) ∈ frontier Q)
    {l u L R : ℝ} (hl : l < 0) (hu : 0 < u) (hL : 0 ≤ L) (hR : 0 < R)
    (hcone : ∀ {t r : ℝ} {x y : X}, t ∈ Icc l u → r ∈ Icc l u →
      x ∈ Metric.ball x₀ R → y ∈ Metric.ball x₀ R → (r,y) ∈ Q →
      t + L * dist x y < r → (t,x) ∈ Q) :
    ∃ δ > 0, δ ≤ R ∧ ∀ x ∈ Metric.ball x₀ δ, (l,x) ∈ Q ∧ (u,x) ∉ Q := by
  let m := min (-l) u
  have hm : 0 < m := lt_min (neg_pos.mpr hl) hu
  have hml : m ≤ -l := min_le_left _ _
  have hmu : m ≤ u := min_le_right _ _
  let δ := min R (m/(4*(L+1)))
  have hδ : 0 < δ := lt_min hR (div_pos hm (by positivity))
  have hδR : δ ≤ R := min_le_left _ _
  have hδc : δ ≤ m/(4*(L+1)) := min_le_right _ _
  have hδm : 4*(L+1)*δ ≤ m := by
    have hr := (le_div_iff₀ (show 0 < 4*(L+1) by positivity)).mp hδc
    simpa only [mul_comm] using hr
  have hδtime : δ < m/2 := by nlinarith only [hδm,mul_nonneg hL hδ.le,hδ]
  have hc : ((0:ℝ),x₀) ∈ closure Q := hp.1
  obtain ⟨q,hq,hqδ⟩ := Metric.mem_closure_iff.mp hc δ hδ
  have hqd : |q.1| < δ ∧ dist q.2 x₀ < δ := by
    rw [Prod.dist_eq,max_lt_iff] at hqδ
    exact ⟨by simpa only [Real.dist_eq,zero_sub,abs_neg] using hqδ.1,
      by rw [dist_comm]; exact hqδ.2⟩
  have hqI : q.1 ∈ Icc l u := by
    have hqt := abs_lt.mp hqd.1
    constructor <;> linarith only [hqt.1,hqt.2,hδtime,hml,hmu,hm]
  have hnot : ((0:ℝ),x₀) ∉ Q := by simpa only [ho.interior_eq] using hp.2
  refine ⟨δ,hδ,hδR,?_⟩
  intro x hx
  have hxd : dist x x₀ < δ := hx
  have hxR : x ∈ Metric.ball x₀ R := hxd.trans_le hδR
  have hqR : q.2 ∈ Metric.ball x₀ R := hqd.2.trans_le hδR
  have htri : dist x q.2 < 2*δ := by
    have he := dist_triangle x x₀ q.2
    rw [dist_comm x₀ q.2] at he
    linarith only [he,hxd,hqd.2]
  have hLtri : L * dist x q.2 ≤ m/2 := by
    have he := mul_le_mul_of_nonneg_left htri.le hL
    nlinarith only [he,hδm,hδ]
  have hLX : L * dist x₀ x ≤ m/2 := by
    rw [dist_comm]
    have he := mul_le_mul_of_nonneg_left hxd.le hL
    nlinarith only [he,hδm,hδ,mul_nonneg hL hδ.le]
  refine ⟨?_,?_⟩
  · have hqlo := (abs_lt.mp hqd.1).1
    exact hcone ⟨le_rfl,(hl.trans hu).le⟩ hqI hxR hqR hq
      (by linarith only [hqlo,hδtime,hml,hLtri])
  · intro hxU
    apply hnot
    exact hcone ⟨hl.le,hu.le⟩ ⟨(hl.trans hu).le,le_rfl⟩
      (Metric.mem_ball_self hR) hxR hxU (by linarith only [hLX,hmu,hm])

end EMClassification

#print axioms EMClassification.localPastBox_boundary_stack
