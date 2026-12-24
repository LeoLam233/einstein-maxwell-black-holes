import GEODESIC_ACTUAL_JOINT_EXP_R2

open Set Filter
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel}

/-- The joint inverse is required on *all* pairs from one common
position ball. All their initial velocities lie strictly within an
independently controlled ball, including the full radial segments. -/
structure ActualNormalBox (A : ActualChartIVP G O z) where
  r : ℝ
  δ : ℝ
  r_pos : 0 < r
  δ_pos : 0 < δ
  e : OpenPartialHomeomorph GeodesicState GeodesicState
  eq_joint : ∀ w, e w = A.joint w
  src : ∀ x ∈ Metric.ball z r, ∀ v : SpaceTimeModel, ‖v‖ < δ →
    (x,v) ∈ e.source ∩ A.domain
  tgt : ∀ x ∈ Metric.ball z r, ∀ y ∈ Metric.ball z r, (x,y) ∈ e.target ∧
    ‖(e.symm (x,y)).2‖ < δ/2 ∧ ContDiffAt ℝ (1+1) e.symm (x,y)

theorem ActualChartIVP.normalBox_exists (A : ActualChartIVP G O z) :
    Nonempty (ActualNormalBox A) := by
  obtain ⟨e,he,h0,h1,hreg⟩ := A.joint_ift
  have hleft : e.symm (z,z) = (z,0) := by
    have h : e (z,0) = (z,z) := (he _).trans A.joint_rest
    exact (congrArg e.symm h.symm).trans (e.left_inv h0)
  obtain ⟨δ,hδ,hB⟩ := Metric.mem_nhds_iff.mp
    ((e.open_source.inter A.domain_open).mem_nhds (show (z,0) ∈ _ from ⟨h0,A.domain_mem⟩))
  have hn : ∀ᶠ w in 𝓝 (z,z), ‖(e.symm w).2‖ < δ/2 := by
    have hlt : ‖(e.symm (z,z)).2‖ < δ/2 := by rw [hleft]; simpa using half_pos hδ
    exact hreg.continuousAt.snd.norm.eventually (gt_mem_nhds hlt)
  have hm : ∀ᶠ w in 𝓝 (z,z), w ∈ e.target ∧ ‖(e.symm w).2‖ < δ/2 ∧
      ContDiffAt ℝ (1+1) e.symm w :=
    by
      filter_upwards [e.open_target.mem_nhds h1,hn,hreg.eventually (by decide)]
        with w hw hsmall hd
      exact ⟨hw,hsmall,hd⟩
  obtain ⟨R,hR,hpair⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨⟨min δ R,δ,lt_min hδ hR,hδ,e,he,?_,?_⟩⟩
  · intro x hx v hv
    apply hB
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨(Metric.mem_ball.mp hx).trans_le (min_le_left _ _),hv⟩
  · intro x hx y hy
    apply hpair
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hx).trans_le (min_le_right _ _),
      (Metric.mem_ball.mp hy).trans_le (min_le_right _ _)⟩

namespace ActualNormalBox

variable {A : ActualChartIVP G O z} (B : ActualNormalBox A)
  {x y v : SpaceTimeModel}

def log (x y : SpaceTimeModel) := (B.e.symm (x,y)).2

theorem velocity_small (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    ‖B.log x y‖ < B.δ/2 := (B.tgt x hx y hy).2.1

theorem log_regular (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    ContDiffAt ℝ (1+1) (fun w : GeodesicState => B.log w.1 w.2) (x,y) :=
  (B.tgt x hx y hy).2.2.snd

theorem log_left (hx : x ∈ Metric.ball z B.r) (hv : ‖v‖ < B.δ) :
    B.log x (A.exp (x,v)) = v := by
  have h := B.e.left_inv (B.src x hx v hv).1
  rw [B.eq_joint] at h
  have e := congrArg Prod.snd h
  exact e

theorem inverse_pair (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    B.e.symm (x,y) = (x,B.log x y) := by
  have h := B.e.right_inv (B.tgt x hx y hy).1
  rw [B.eq_joint] at h
  have e := congrArg Prod.fst h
  exact Prod.ext e rfl

theorem log_right (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    A.exp (x,B.log x y) = y := by
  have h := B.e.right_inv (B.tgt x hx y hy).1
  rw [B.eq_joint,B.inverse_pair hx hy] at h
  have e := congrArg Prod.snd h
  exact e

theorem velocity_unique (hx : x ∈ Metric.ball z B.r) (hv : ‖v‖ < B.δ)
    (he : A.exp (x,v) = y) : v = B.log x y :=
  (B.log_left hx hv).symm.trans (congrArg (B.log x) he)

theorem radial_domain (hx : x ∈ Metric.ball z B.r) (hv : ‖v‖ < B.δ)
    {s : ℝ} (hs : |s| ≤ 1) : (x,s • v) ∈ A.domain := by
  refine (B.src x hx _ ?_).2
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt hv

theorem geodesic_to (hx : x ∈ Metric.ball z B.r) (hy : y ∈ Metric.ball z B.r) :
    let c := A.unitArc (x,B.log x y)
    c 0 = (x,B.log x y) ∧ (c 1).1 = y ∧ TrueGeodesicArc G O c (Icc (-1) 1) := by
  have hm := (B.src x hx _ ((B.velocity_small hx hy).trans (half_lt_self B.δ_pos))).2
  exact ⟨A.unitArc_zero _,(A.unitArc_one hm).trans (B.log_right hx hy),A.unitArc_true hm⟩

end ActualNormalBox
end
end EMClassification
#print axioms EMClassification.ActualChartIVP.normalBox_exists
#print axioms EMClassification.ActualNormalBox.velocity_small
#print axioms EMClassification.ActualNormalBox.log_regular
#print axioms EMClassification.ActualNormalBox.log_left
#print axioms EMClassification.ActualNormalBox.log_right
#print axioms EMClassification.ActualNormalBox.velocity_unique
#print axioms EMClassification.ActualNormalBox.radial_domain
#print axioms EMClassification.ActualNormalBox.geodesic_to
