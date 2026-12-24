import NULL_AREA_MOVING_PRIMITIVE_LIP_R3

open Set Filter Function MeasureTheory
open scoped Topology ContDiff
namespace EMClassification
noncomputable section

/-- Real horizontal slice of the physical graph box: integrate the
horizontal weighted derivative below the moving height and obtain the
negative height-slope boundary term. The height itself may be nonsmooth. -/
theorem movingBoxPrimitive_horizontal_flux
    {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ 1 W)
    {l a b m n : ℝ} (hab : a ≤ b)
    {H : ℝ → ℝ} {K : NNReal} (hH : LipschitzOnWith K H (Icc a b))
    (hRange : MapsTo H (Icc a b) (Icc m n))
    (hLo : movingBoxPrimitive W l (a,H a) = 0)
    (hHi : movingBoxPrimitive W l (b,H b) = 0)
    (hB : IntegrableOn (fun x => deriv H x * W (x,H x)) (Ioc a b))
    (hJ : IntegrableOn (fun x => ∫ u in l..H x, fderiv ℝ W (x,u) (1,0)) (Ioc a b)) :
    (∫ x in Ioc a b, ∫ u in l..H x, fderiv ℝ W (x,u) (1,0)) =
      -(∫ x in Ioc a b, deriv H x * W (x,H x)) := by
  obtain ⟨C,hC⟩ := movingBoxPrimitive_lipschitzOn_rect hW l a b m n
  let E : ℝ → ℝ × ℝ := fun x => (x,H x)
  have he : LipschitzOnWith (1 ⊔ K) E (Icc a b) :=
    (LipschitzWith.id.lipschitzOnWith (s:=Icc a b)).prodMk hH
  have hmaps : MapsTo E (Icc a b) (Icc a b ×ˢ Icc m n) :=
    fun x hx => ⟨hx,hRange hx⟩
  have hLip := hC.comp he hmaps
  rw [← uIcc_of_le hab] at hLip
  have hH' : LipschitzOnWith K H (uIcc a b) := by simpa only [uIcc_of_le hab] using hH
  have hAe : ∀ᵐ x ∂volume.restrict (Ioc a b), DifferentiableAt ℝ H x := by
    filter_upwards [ae_restrict_of_ae hH'.absolutelyContinuousOnInterval.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioc] with x hD hx
    rw [uIcc_of_le hab] at hD
    exact hD ⟨hx.1.le,hx.2⟩
  exact nullFlux_horizontal_line hab hLip hLo hHi hB hJ
    (hAe.mono fun x hx => (movingBoxPrimitive_graph_jet hW hx.hasDerivAt).deriv.trans (add_comm _ _))

end
end EMClassification
#print axioms EMClassification.movingBoxPrimitive_horizontal_flux
