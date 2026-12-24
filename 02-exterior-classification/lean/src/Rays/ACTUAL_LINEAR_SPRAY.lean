import RAY_ACTUAL_VARIATION_RAW
import RAY_ACTUAL_JACOBI_INDEX_R3
import GEODESIC_ACTUAL_SPRAY_UNIQUENESS_R2

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
open GeodesicPath
noncomputable section

def LinearArc (G : Cov2) (c W : ℝ → GeodesicState) : Prop :=
  ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt W (fderiv ℝ (geodesicField G) (c t) (W t)) t

namespace ActualChartIVP
variable {G : Cov2} {O : Set SpaceTimeModel} {z : SpaceTimeModel} (A : ActualChartIVP G O z)

theorem unit_variation (hg : RegularSpray G O) {x : GeodesicState} (hx : x ∈ A.domain)
    (w : GeodesicState) :
    ∃ W : ℝ → GeodesicState, LinearArc G (A.unitArc x) W ∧
      ∀ c : ℝ → GeodesicState, c 0 = x → HasDerivAt c w 0 →
        ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun s => A.unitArc (c s) t) (W t) 0 := by
  let L := geodesicStateScale A.T
  let S := geodesicStateScale A.T⁻¹
  obtain ⟨W,hW⟩ := A.raw_variation hg (x:=S x) hx (S w)
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : A.T*t ∈ Icc (-A.T) A.T :=
    ⟨(neg_nonpos.mpr A.pos.le).trans (mul_nonneg A.pos.le ht.1),
      (mul_le_of_le_one_right A.pos.le ht.2)⟩
  refine ⟨fun t => L (W (A.T*t)),?_,?_⟩
  · intro t ht
    have hf : HasDerivAt (fun r : ℝ => A.T*r) A.T t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul A.T
    have he := (hW ⟨_,hm t ht⟩).1
    have hq := L.hasFDerivAt.comp_hasDerivAt t (he.scomp t hf)
    have ho := (A.arc_true (x:=S x) hx _ (hm t ht)).1
    unfold unitArc
    rw [spray_scale_deriv hg ho]
    exact hq
  intro c h₀ hc t ht
  have hsc : HasDerivAt (S ∘ c) (S w) 0 := S.hasFDerivAt.comp_hasDerivAt _ hc
  have he := (hW ⟨_,hm t ht⟩).2 _ (congrArg S h₀) hsc
  exact L.hasFDerivAt.comp_hasDerivAt _ he

end ActualChartIVP
end
end EMClassification

open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification
noncomputable section
variable {G : Cov2} {O : Set SpaceTimeModel}

/-- Covariant velocity variation, not the vertical coordinate alone. -/
def covVariation (G : Cov2) (x w : GeodesicState) :=
  w.2 + chartGamma G x.1 x.2 w.1

def linearSpray (G : Cov2) (x w : GeodesicState) : GeodesicState :=
  (w.2,-(fderiv ℝ (chartGamma G) x.1 w.1 x.2 x.2 +
         chartGamma G x.1 w.2 x.2 + chartGamma G x.1 x.2 w.2))

theorem spray_fderiv {x : GeodesicState} (h : MetricConnectionAt G x.1)
    (hd : DifferentiableAt ℝ (geodesicField G) x) (w : GeodesicState) :
    fderiv ℝ (geodesicField G) x w = linearSpray G x w := by
  let c := fun t : ℝ => x + t • w
  have h0 : c 0 = x := by simp [c]
  have hc : HasDerivAt c w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add x
  have hx : HasDerivAt (fun s => (c s).1) w.1 0 :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt _ hc
  have hk : HasDerivAt (fun s => (c s).2) w.2 0 :=
    (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt _ hc
  have hb := h.gamma_deriv hx (congrArg Prod.fst h0) hk hk
  rw [h0] at hb
  apply (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm).unique
  apply (hk.prodMk hb.neg).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => Prod.ext rfl (chartGamma_geodesic G _ _)

theorem linearSpray_identity {x : GeodesicState} (h : MetricConnectionAt G x.1)
    (w : GeodesicState) :
    (linearSpray G x w).2 +
      (fderiv ℝ (chartGamma G) x.1 x.2 x.2 w.1 +
        chartGamma G x.1 (geodesicField G x).2 w.1 + chartGamma G x.1 x.2 w.2) =
    -chartR G x.1 w.1 x.2 x.2 - chartGamma G x.1 x.2 (covVariation G x w) := by
  have h' : (geodesicField G x).2 = -chartGamma G x.1 x.2 x.2 := chartGamma_geodesic _ _ _
  rw [h',linearSpray,chartR,covVariation]
  simp only [map_neg,neg_apply,map_add,h.torsion w.2 x.2,h.torsion (chartGamma G x.1 x.2 x.2) w.1]
  abel

theorem covVariation_jet {c W : ℝ → GeodesicState} {t : ℝ} {I : Set ℝ}
    (h : MetricConnectionAt G (c t).1)
    (hc : TrueGeodesicArc G O c I) (ht : t ∈ I)
    (hw : HasDerivAt W (linearSpray G (c t) (W t)) t) :
    CovDerivAt G c (fun s => (W s).1) (covVariation G (c t) (W t)) t ∧
    CovDerivAt G c (fun s => covVariation G (c s) (W s))
      (-chartR G (c t).1 (W t).1 (c t).2 (c t).2) t := by
  have hj : HasDerivAt (fun s => (W s).1) (W t).2 t :=
    (ContinuousLinearMap.fst ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t hw
  have hp : HasDerivAt (fun s => (W s).2) (linearSpray G (c t) (W t)).2 t :=
    (ContinuousLinearMap.snd ℝ SpaceTimeModel SpaceTimeModel).hasFDerivAt.comp_hasDerivAt t hw
  constructor
  · rw [CovDerivAt,covVariation,add_sub_cancel_right]
    exact hj
  have hm := hp.add (h.gamma_deriv (hc.position_jet ht) rfl (hc.velocity_jet ht) hj)
  rw [linearSpray_identity h] at hm
  exact hm

end
end EMClassification
#print axioms EMClassification.ActualChartIVP.unit_variation
#print axioms EMClassification.spray_fderiv
#print axioms EMClassification.linearSpray_identity
#print axioms EMClassification.covVariation_jet
