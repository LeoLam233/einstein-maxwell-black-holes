import RAY_ACTUAL_GRAM_AREA_R3
import GEODESIC_ACTUAL_CONNECTION_DIFFERENTIAL

namespace EMClassification

/-- Metric compatibility converts the backward derivative of the actual
variation pairing to the negative of the future covariant derivative. -/
theorem reverse_screen_pair_jet {G : Cov2} {x J K : ℝ → SpaceTimeModel}
    {s : ℝ} {k P Q : SpaceTimeModel} (hg : MetricConnectionAt G (x s))
    (hx : HasDerivAt x (-k) s) (hJ : HasDerivAt J (-P) s)
    (hK : HasDerivAt K (-Q) s) :
    HasDerivAt (fun t => chartB G (x t) (J t) (K t))
      (-(chartB G (x s) (P + chartGamma G (x s) k (J s)) (K s) +
         chartB G (x s) (J s) (Q + chartGamma G (x s) k (K s)))) s := by
  have h := hg.pair_deriv hx rfl hJ hK
  simp only [map_neg,neg_apply,← neg_add] at h
  exact h

theorem reverse_screen_gram_jet {G : Cov2} {x J K : ℝ → SpaceTimeModel}
    {s : ℝ} {k P Q : SpaceTimeModel} (hg : MetricConnectionAt G (x s))
    (hx : HasDerivAt x (-k) s) (hJ : HasDerivAt J (-P) s)
    (hK : HasDerivAt K (-Q) s)
    (hs : ∀ u v, chartB G (x s) u v = chartB G (x s) v u) :
    let B := chartB G (x s)
    let U := P + chartGamma G (x s) k (J s)
    let V := Q + chartGamma G (x s) k (K s)
    HasDerivAt (fun t =>
      rayGramDet (chartB G (x t) (J t) (J t)) (chartB G (x t) (J t) (K t))
        (chartB G (x t) (K t) (K t)))
      (-(2 * (B (K s) (K s) * B (J s) U -
        B (J s) (K s) * (B (K s) U + B (J s) V) + B (J s) (J s) * B (K s) V))) s := by
  dsimp only
  let B := chartB G (x s)
  let U := P + chartGamma G (x s) k (J s)
  let V := Q + chartGamma G (x s) k (K s)
  have ha := reverse_screen_pair_jet hg hx hJ hJ
  have hb := reverse_screen_pair_jet hg hx hJ hK
  have hd := reverse_screen_pair_jet hg hx hK hK
  have hea : -(B U (J s) + B (J s) U) = 2 * (-B (J s) U) := by
    rw [hs U (J s)]
    ring
  have heb : -(B U (K s) + B (J s) V) = -B (K s) U + (-B (J s) V) := by
    rw [hs U (K s)]
    ring
  have hed : -(B V (K s) + B (K s) V) = 2 * (-B (K s) V) := by
    rw [hs V (K s)]
    ring
  change HasDerivAt _ (-(B U (J s) + B (J s) U)) s at ha
  change HasDerivAt _ (-(B U (K s) + B (J s) V)) s at hb
  change HasDerivAt _ (-(B V (K s) + B (K s) V)) s at hd
  rw [hea] at ha
  rw [heb] at hb
  rw [hed] at hd
  have h := rayGramDet_hasDeriv ha hb hd
  have he : 2 * (B (K s) (K s) * (-B (J s) U) -
        B (J s) (K s) * (-B (K s) U + (-B (J s) V)) + B (J s) (J s) * (-B (K s) V)) =
      -(2 * (B (K s) (K s) * B (J s) U -
        B (J s) (K s) * (B (K s) U + B (J s) V) + B (J s) (J s) * B (K s) V)) := by ring
  rw [← he]
  exact h

end EMClassification

#print axioms EMClassification.reverse_screen_pair_jet
#print axioms EMClassification.reverse_screen_gram_jet
