import RAY_ACTUAL_FLIGHT_EXACT_LIFT
import RAY_ACTUAL_SHORTER_RELATIONS_R3

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

attribute [local instance] actualPathCoverTopology
namespace ClassificationInput
noncomputable section
variable {H : ClassificationInput (M:=M) (S:=S)} {x0 : H.outside}
    {x y z : actualPathClassCover x0}

theorem NormalLeg.prefix_lifted_eq (L : H.NormalLeg x0 x y) {r t : ℝ}
    (hr : 0 < r) (ht : t ∈ Icc (0:ℝ) r) {w : SpaceTimeModel}
    (h : H.Flight t (phaseScale r⁻¹ L.srcPhase) (H.coverPoint x0 z,w)) :
    z = L.lifted (r⁻¹*t) := by
  obtain ⟨w',hprefix,_,_,_,_,_⟩ := L.flight_exact_lifted hr ht
  exact H.cover_injective x0 (Subtype.ext (congrArg Prod.fst (h.right hprefix)))

namespace ActualSphereRay
variable {R : ℝ} {hR : H.R < R} {E : H.ActualSphereRay x0 hR}
    {s : ℝ} {k : SpaceTimeModel} {f : PhaseMap M}

theorem Shot.ordered_prefix_distinct (h : E.Shot x s k f)
    {a b : ℝ} (ha : a ∈ Icc (0:ℝ) s) (hb : b ∈ Icc (0:ℝ) s) (hab : a < b)
    {y z : actualPathClassCover x0} {v w : SpaceTimeModel}
    (hy : H.Flight a (H.coverPoint x0 x,k) (H.coverPoint x0 y,v))
    (hz : H.Flight b (H.coverPoint x0 x,k) (H.coverPoint x0 z,w)) :
    y ≠ z := by
  induction h generalizing a b y z v w with
  | @last x L r hr he =>
    have hi := L.prefix_lifted_eq hr ha hy
    have hj := L.prefix_lifted_eq hr hb hz
    intro heq
    have hscaled (q : ℝ) (hq : q ∈ Icc (0:ℝ) r) : r⁻¹*q ∈ Icc (0:ℝ) 1 := by
      refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) hq.1,?_⟩
      calc
        r⁻¹*q ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hq.2 (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    have he' := L.lifted_injective (hscaled a ha) (hscaled b hb) (hi.symm.trans (heq.trans hj))
    exact (mul_lt_mul_of_pos_left hab (inv_pos.mpr hr)).ne he'
  | @cons x m L r s k f tail hr he ih =>
    have hd : phaseScale r⁻¹ L.dstPhase = (H.coverPoint x0 m,k) := by
      refine Prod.ext rfl ?_
      change r⁻¹ • (show SpaceTimeModel from L.k1) = k
      rw [he,inv_smul_smul₀ hr.ne']
    have hhead := L.flight_scale hr
    rw [hd] at hhead
    have hscaled (q : ℝ) (hq : q ∈ Icc (0:ℝ) r) : r⁻¹*q ∈ Icc (0:ℝ) 1 := by
      refine ⟨mul_nonneg (inv_nonneg.mpr hr.le) hq.1,?_⟩
      calc
        r⁻¹*q ≤ r⁻¹*r := mul_le_mul_of_nonneg_left hq.2 (inv_nonneg.mpr hr.le)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    by_cases hbr : b ≤ r
    · have har := hab.le.trans hbr
      have ha' : a ∈ Icc (0:ℝ) r := ⟨ha.1,har⟩
      have hb' : b ∈ Icc (0:ℝ) r := ⟨hb.1,hbr⟩
      have hi := L.prefix_lifted_eq hr ha' hy
      have hj := L.prefix_lifted_eq hr hb' hz
      intro heq
      have he' := L.lifted_injective (hscaled a ha') (hscaled b hb') (hi.symm.trans (heq.trans hj))
      exact (mul_lt_mul_of_pos_left hab (inv_pos.mpr hr)).ne he'
    · have hb' : b-r ∈ Icc (0:ℝ) s := ⟨sub_nonneg.mpr (le_of_not_ge hbr),by linarith only [hb.2]⟩
      obtain ⟨z',w',h₂,_,hmz,_,hmne,_⟩ := tail.split_lifted hb'
      have hf₂ := hhead.comp h₂
      rw [show r+(b-r) = b by ring] at hf₂
      have hzz : z = z' :=
        H.cover_injective x0 (Subtype.ext (congrArg Prod.fst (hz.right hf₂)))
      by_cases har : a ≤ r
      · have ha' : a ∈ Icc (0:ℝ) r := ⟨ha.1,har⟩
        have hy' := L.prefix_lifted_eq hr ha' hy
        have hm' := (L.lifted_between _ (hscaled a ha')).2
        rw [← hy'] at hm'
        intro hEq
        rw [hEq,hzz] at hm'
        exact hmne (sub_pos.mpr (lt_of_not_ge hbr))
          (H.coverReach_antisymm x0 hmz hm').symm
      · have ha' : a-r ∈ Icc (0:ℝ) s := ⟨sub_nonneg.mpr (le_of_not_ge har),by linarith only [ha.2]⟩
        obtain ⟨y',v',h₁,_,_,_,_,_⟩ := tail.split_lifted ha'
        have hf₁ := hhead.comp h₁
        rw [show r+(a-r) = a by ring] at hf₁
        have hyy : y = y' :=
          H.cover_injective x0 (Subtype.ext (congrArg Prod.fst (hy.right hf₁)))
        rw [hyy,hzz]
        exact ih ha' hb' (sub_lt_sub_right hab r) h₁ h₂

end ActualSphereRay
end
end ClassificationInput
end EMClassification

#print axioms EMClassification.ClassificationInput.NormalLeg.prefix_lifted_eq
#print axioms EMClassification.ClassificationInput.ActualSphereRay.Shot.ordered_prefix_distinct
