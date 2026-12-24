import GEODESIC_ACTUAL_RICCI_SCREEN_R2

open Set Filter Function
open scoped Topology ContDiff Manifold
namespace EMClassification
noncomputable section

abbrev VariationState := GeodesicState × GeodesicState

def sqSpeed (G : Cov2) (z : GeodesicState) := chartB G z.1 z.2 z.2

/-- Half the first variation of the squared speed. -/
def speedSlot (G : Cov2) (z : VariationState) : ℝ :=
  chartB G z.1.1 (z.2.2 + chartGamma G z.1.1 z.2.1 z.1.2) z.1.2

def mixedSlot (G : Cov2) (x k V P A Q : SpaceTimeModel) : ℝ :=
  chartB G x
    (Q + (fderiv ℝ (chartGamma G) x V V k + chartGamma G x A k + chartGamma G x V P)
       + chartGamma G x V (P + chartGamma G x V k)) k +
    chartB G x (P + chartGamma G x V k) (P + chartGamma G x V k)

def accSlot (G : Cov2) (x k V P A Q : SpaceTimeModel) : SpaceTimeModel :=
  Q + (fderiv ℝ (chartGamma G) x k V V + chartGamma G x P V + chartGamma G x V P)
    + chartGamma G x k (A + chartGamma G x V V)

variable {G : Cov2} {x k V P A Q : SpaceTimeModel} {t : ℝ}

theorem speed_slot_deriv {c w : ℝ → SpaceTimeModel}
    (hc : HasDerivAt c V t) (hw : HasDerivAt w P t) (h : MetricConnectionAt G (c t)) :
    HasDerivAt (fun s => sqSpeed G (c s,w s))
      (2 * speedSlot G ((c t,w t),(V,P))) t := by
  have hd := h.pair_deriv hc rfl hw hw
  rw [h.symm (w t) _,← two_mul] at hd
  exact hd

theorem mixed_slot_deriv {c w u v : ℝ → SpaceTimeModel}
    (hc : HasDerivAt c V t) (hw : HasDerivAt w P t)
    (hu : HasDerivAt u A t) (hv : HasDerivAt v Q t)
    (h : MetricConnectionAt G (c t)) (hV : u t = V) (hP : v t = P) :
    HasDerivAt (fun s => speedSlot G ((c s,w s),(u s,v s)))
      (mixedSlot G (c t) (w t) V P A Q) t := by
  have hΓ := h.gamma_deriv hc rfl hu hw
  have hd := h.pair_deriv hc rfl (hv.add hΓ) hw
  simp only [Pi.add_apply,hV,hP] at hd
  exact hd

theorem speedSlot_smooth {M : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
    [IsManifold STModel 1 M] (g : MetricField M) (hg : SmoothTwoTensor g)
    (hL : LorentzSignature g) (p : M) {z : VariationState}
    (hz : z.1.1 ∈ (extChartAt STModel p).target) :
    ContDiffAt ℝ 1 (speedSlot (coordTensor g p)) z := by
  have hx : ContDiffAt ℝ 1 (fun a : VariationState => a.1.1) z := contDiffAt_fst.fst
  have hk : ContDiffAt ℝ 1 (fun a : VariationState => a.1.2) z := contDiffAt_fst.snd
  have hV : ContDiffAt ℝ 1 (fun a : VariationState => a.2.1) z := contDiffAt_snd.fst
  have hP : ContDiffAt ℝ 1 (fun a : VariationState => a.2.2) z := contDiffAt_snd.snd
  have ht := (isOpen_extChartAt_target p).mem_nhds hz
  have hb := (((actualChartB_smooth g hg p).contDiffAt ht).of_le
    (show (1 : WithTop ENat) ≤ ∞ by simp)).comp z hx
  have hγ := (((actualChartGamma_smooth g hg hL p).contDiffAt ht).of_le
    (show (1 : WithTop ENat) ≤ ∞ by simp)).comp z hx
  exact (hb.clm_apply (hP.add ((hγ.clm_apply hV).clm_apply hk))).clm_apply hk

theorem mixedSlot_fderiv (h : MetricConnectionAt G x)
    (hd : DifferentiableAt ℝ (speedSlot G) ((x,k),(V,P))) :
    fderiv ℝ (speedSlot G) ((x,k),(V,P)) ((V,P),(A,Q)) = mixedSlot G x k V P A Q := by
  let R := fun (a b : SpaceTimeModel) (s : ℝ) => a + s • b
  have hz (a b : SpaceTimeModel) : R a b 0 = a := by simp [R]
  have hr (a b : SpaceTimeModel) : HasDerivAt (R a b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have h1 := ((hr x V).prodMk (hr k P)).prodMk ((hr V A).prodMk (hr P Q))
  have h2 := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp only [hz])
  have h3 := mixed_slot_deriv (hr x V) (hr k P) (hr V A) (hr P Q)
    (show MetricConnectionAt G (R x V 0) by rw [hz];exact h) (hz V A) (hz P Q)
  rw [hz,hz] at h3
  exact h2.unique h3

/-- Sign and slot order are fixed by the curvature of the supplied metric.
In particular the Jacobi term carries a minus sign. -/
theorem mixedSlot_index (h : MetricConnectionAt G x)
    (hn : ∀ᶠ y in 𝓝 x, MetricConnectionAt G y) (k V P A Q : SpaceTimeModel) :
    mixedSlot G x k V P A Q =
      chartB G x (P + chartGamma G x V k) (P + chartGamma G x V k)
      - tidal G x k V + chartB G x (accSlot G x k V P A Q) k := by
  have he := h.skew hn V k V k
  unfold mixedSlot accSlot tidal
  rw [h.torsion A k,h.torsion P V]
  simp only [chartR,map_sub,sub_apply,map_add,add_apply] at he ⊢
  linarith only [he]

end
end EMClassification
#print axioms EMClassification.speed_slot_deriv
#print axioms EMClassification.mixed_slot_deriv
#print axioms EMClassification.speedSlot_smooth
#print axioms EMClassification.mixedSlot_fderiv
#print axioms EMClassification.mixedSlot_index
