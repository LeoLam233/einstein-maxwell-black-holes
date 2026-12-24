import integration_tod3.StationaryActualRationalGeometry
import integration_tod3.StationaryRankMetricInverse

/-! All slots of the actual transformed metric and its precise
matrix inverse share the same regular polynomial denominator D.
This is the concrete input to the Christoffel/Ricci jet closure. -/
namespace EMClassification.Tod3.StationaryTransform
open scoped BigOperators ContDiff
noncomputable section

theorem actual_ratJet_matrix_mul (D : JetPoly SpaceTimeModel) (U : Set SpaceTimeModel) (n : ℕ∞ω)
    (A B : SpaceTimeModel→ℝ→R4)
    (ha : ∀ i j,RationalJetOn D U n (fun x s=>A x s i j))
    (hb : ∀ i j,RationalJetOn D U n (fun x s=>B x s i j)) (i j : Ix4) :
    RationalJetOn D U n (fun x s=>(A x s*B x s) i j) := by
  simp only [Matrix.mul_apply]
  exact actual_ratJetOn_sum D U n Finset.univ _ (fun k _=>
    actual_ratJetOn_mul D U n (ha i k) (hb k j))

theorem actual_ratJet_rankA (D : JetPoly SpaceTimeModel) (U : Set SpaceTimeModel) (n : ℕ∞ω)
    (T : SpaceTimeModel→V4) (w : SpaceTimeModel→ℝ→V4)
    (hT : ∀ i,ContDiffOn ℝ n (fun x=>T x i) U) (hU : IsOpen U)
    (hw : ∀ i,RationalJetOn D U n (fun x s=>w x s i)) (i j : Ix4) :
    RationalJetOn D U n (fun x s=>actualRankA (T x) (w x s) (D.eval x s) i j) := by
  simp only [actualRankA,Matrix.add_apply,rankTerm_slot,div_eq_mul_inv]
  exact actual_ratJetOn_add D U n (actual_ratJetOn_const D U n ((1:R4) i j))
    (actual_ratJetOn_mul D U n
      (actual_ratJetOn_chart D U n (fun x=>T x i)
        (fun x hx=>(hT i x hx).contDiffAt (hU.mem_nhds hx)))
      (actual_ratJetOn_mul D U n (hw j) (actual_ratJetOn_denInv D U n)))

theorem actual_ratJet_rankB (D : JetPoly SpaceTimeModel) (U : Set SpaceTimeModel) (n : ℕ∞ω)
    (T : SpaceTimeModel→V4) (w : SpaceTimeModel→ℝ→V4)
    (hT : ∀ i,ContDiffOn ℝ n (fun x=>T x i) U) (hU : IsOpen U)
    (hw : ∀ i,RationalJetOn D U n (fun x s=>w x s i)) (i j : Ix4) :
    RationalJetOn D U n (fun x s=>actualRankB (T x) (w x s) i j) := by
  simp only [actualRankB,Matrix.sub_apply,rankTerm_slot]
  exact actual_ratJetOn_sub D U n (actual_ratJetOn_const D U n ((1:R4) i j))
    (actual_ratJetOn_mul D U n
      (actual_ratJetOn_chart D U n (fun x=>T x i)
        (fun x hx=>(hT i x hx).contDiffAt (hU.mem_nhds hx))) (hw j))

theorem actual_ratJet_rankMetric (D : JetPoly SpaceTimeModel) (U : Set SpaceTimeModel) (n : ℕ∞ω)
    (g : Cov2) (T : SpaceTimeModel→V4) (w : SpaceTimeModel→ℝ→V4)
    (hU : IsOpen U) (hD : ∀ x∈U,D.reg n x)
    (hg : ∀ i j,ContDiffOn ℝ n (fun x=>g x i j) U)
    (hT : ∀ i,ContDiffOn ℝ n (fun x=>T x i) U)
    (hw : ∀ i,RationalJetOn D U n (fun x s=>w x s i)) (i j : Ix4) :
    RationalJetOn D U n (fun x s=>actualRankMetric (g x) (T x) (w x s) (D.eval x s) i j) := by
  let A : SpaceTimeModel→ℝ→R4 := fun x s=>actualRankA (T x) (w x s) (D.eval x s)
  have ha := actual_ratJet_rankA D U n T w hT hU hw
  have hg' (i j : Ix4) : RationalJetOn D U n (fun x _=>g x i j) :=
    actual_ratJetOn_chart D U n (fun x=>g x i j) (fun x hx=>(hg i j x hx).contDiffAt (hU.mem_nhds hx))
  simpa only [actualRankMetric,Matrix.smul_apply,smul_eq_mul] using
    actual_ratJetOn_mul D U n (actual_ratJetOn_poly D D U n hD)
      (actual_ratJet_matrix_mul D U n (fun x s=>(A x s).transpose*g x) A
        (fun a b=>actual_ratJet_matrix_mul D U n (fun x s=>(A x s).transpose) (fun x _=>g x)
          (fun p q=>ha q p) hg' a b) ha i j)

theorem actual_ratJet_rankMetricInverse (D : JetPoly SpaceTimeModel) (U : Set SpaceTimeModel)
    (n : ℕ∞ω) (g : Cov2) (T : SpaceTimeModel→V4) (w : SpaceTimeModel→ℝ→V4)
    (hU : IsOpen U)
    (hg : ∀ i j,ContDiffOn ℝ n (fun x=>((g x)⁻¹) i j) U)
    (hg0 : ∀ x∈U,IsUnit (g x).det)
    (hT : ∀ i,ContDiffOn ℝ n (fun x=>T x i) U)
    (hw : ∀ i,RationalJetOn D U n (fun x s=>w x s i))
    (hW : ∀ x∈U,∀ s,(∑ i,T x i*w x s i)=1-D.eval x s) (i j : Ix4) :
    RationalJetOn D U n (fun x s=>(actualRankMetric (g x) (T x) (w x s) (D.eval x s))⁻¹ i j) := by
  let B : SpaceTimeModel→ℝ→R4 := fun x s=>actualRankB (T x) (w x s)
  have hb := actual_ratJet_rankB D U n T w hT hU hw
  have hg' (i j : Ix4) : RationalJetOn D U n (fun x _=>((g x)⁻¹) i j) :=
    actual_ratJetOn_chart D U n (fun x=>((g x)⁻¹) i j)
      (fun x hx=>(hg i j x hx).contDiffAt (hU.mem_nhds hx))
  have hr : RationalJetOn D U n (fun x s=>(D.eval x s)⁻¹*(B x s*(g x)⁻¹*(B x s).transpose) i j) :=
    actual_ratJetOn_mul D U n (actual_ratJetOn_denInv D U n)
      (actual_ratJet_matrix_mul D U n (fun x s=>B x s*(g x)⁻¹) (fun x s=>(B x s).transpose)
        (fun a b=>actual_ratJet_matrix_mul D U n B (fun x _=>(g x)⁻¹) hb hg' a b)
        (fun a b=>hb b a) i j)
  refine actual_ratJetOn_congr D U n hr (fun x hx s hs=>?_ )
  have h := actual_rank_metric_inverse_explicit (g x) (T x) (w x s) (D.eval x s)
    hs (hg0 x hx) (hW x hx s)
  exact (congrArg (fun P : R4=>P i j) h).symm

#print axioms actual_ratJet_rankMetric
#print axioms actual_ratJet_rankMetricInverse
end
end EMClassification.Tod3.StationaryTransform

