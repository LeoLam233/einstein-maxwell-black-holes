import CLASSIFICATION_TARGET_G_R2

/- Independent consequences of the actual type of the classification conclusion.
   This file imports the definitions only. See Endpoint.lean for instantiation. -/
namespace EMClassification.C30RAudit
open scoped Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false
variable {M S : Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

def Δ₁ (m e b J : ℝ) : ℝ := m^4 - m^2 * (Real.sqrt (e^2+b^2))^2 - J^2

lemma squares (a t : ℝ) :
    (a * Real.cos t)^2 + (a * Real.sin t)^2 = a^2 := by
  rw [mul_pow, mul_pow, ← mul_add, add_comm ((Real.cos t)^2), Real.sin_sq_add_cos_sq, mul_one]

def readout (H : ClassificationInput (M:=M) (S:=S)) : Prop :=
  ∃ out : TopologicalEnd (OrbitSpace H.flow H.outside),
    IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι out ∧
    ∃ k : ℕ, 0 < k ∧ Nonempty (Fin k ≃ InnerEnds H.flow H.outside out) ∧
    ∃ (e b m scale J : ℝ) (D : MetricField M),
      ChargesFrom H D e b ∧ ReadsRestMassAt H m scale ∧
      0 < m ∧ 0 ≤ J ∧ 0 ≤ Δ₁ m e b J ∧
      ((k = 1 ∧ ∃ (p : KNParameters) (θ : ℝ),
        MatchesElectricKNAt H p scale θ ∧ p.CalibratesAngularMomentum ∧
        p.GeometricEndDegeneracy ∧ p.mass = m ∧ J = m*p.spin ∧
        p.spin^2 + e^2 + b^2 ≤ m^2 ∧
        (Δ₁ m e b J > 0 → p.spin^2 + e^2 + b^2 < m^2) ∧
        (Δ₁ m e b J = 0 ↔ p.degenerate) ∧
        (Δ₁ m e b J = 0 → J ≠ 0 → 0 < p.spin ∧ Real.sqrt (e^2+b^2) < m) ∧
        (Δ₁ m e b J = 0 → J = 0 → p.spin = 0 ∧ e^2+b^2=m^2)) ∨
       (2 ≤ k ∧ ∃ (P : MPCenters k) (θ : ℝ) (h : ChartDiffeo H.outside (MPregion P)),
         MatchesMPInAt H P scale θ h ∧ P.GeometricEndDegeneracy ∧ MPPhysicalCenterCharges H P θ h D ∧
         m = ∑ i, P.mass i ∧ J=0 ∧ Real.sqrt (e^2+b^2)=m ∧ Δ₁ m e b J = 0))

theorem from_statement (H : ClassificationInput (M:=M) (S:=S))
    (h : ExteriorClassificationConclusion H) : readout H := by
  obtain ⟨out, ho, k, hk, hends, e,b,m,scale,D,hch,hm, hkn | hmp⟩ := h
  · obtain ⟨hk1,p,θ,he,hJ,hg,hpm,heq,hbq⟩ := hkn
    have hp : 0 < m := hpm ▸ p.mass_pos
    have hq : e^2 + b^2 = p.electric^2 := by rw [heq,hbq,squares]
    have hqr := Real.sq_sqrt (show 0 ≤ e^2+b^2 by positivity)
    have hsum : p.spin^2 + e^2 + b^2 ≤ m^2 := by
      have hd := p.discriminant_nonneg
      rw [he.1,hpm] at hd
      linarith
    have hid : Δ₁ m e b (m*p.spin) = m^2 * (m^2 - (p.spin^2+e^2+b^2)) := by
      unfold Δ₁
      rw [hqr]
      ring
    have hdeg : Δ₁ m e b (m*p.spin) = 0 ↔ p.degenerate := by
      rw [hid, mul_eq_zero, or_iff_right (ne_of_gt (sq_pos_of_pos hp))]
      unfold KNParameters.degenerate KNParameters.qsq
      rw [sub_eq_zero, hpm, add_assoc, hq, he.1, zero_pow (by decide : 2 ≠ 0), add_zero]
    refine ⟨out,ho,k,hk,hends,e,b,m,scale,m*p.spin,D,hch,hm,hp,
      mul_nonneg hp.le p.spin_nonneg, ?_, Or.inl ⟨hk1,p,θ,he,hJ,hg,hpm,rfl,hsum,?_,hdeg,?_,?_⟩⟩
    · rw [hid]
      exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hsum)
    · intro hpos
      exact hsum.lt_of_ne (fun heq' => by rw [hid, heq',sub_self,mul_zero] at hpos; exact lt_irrefl _ hpos)
    · intro _ hj
      have hs := p.spin_nonneg.lt_of_ne (fun h0 => hj (by rw [← h0,mul_zero]))
      exact ⟨hs, by nlinarith only [hqr, hp, hsum, sq_pos_of_pos hs, Real.sqrt_nonneg (e^2+b^2)]⟩
    · intro hz hzero
      have hs := (mul_eq_zero.mp hzero).resolve_left hp.ne'
      rw [hid,hs,zero_pow (by decide : 2 ≠ 0),zero_add] at hz
      exact ⟨hs,(sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sq_pos_of_pos hp).ne')).symm⟩
  · obtain ⟨hk2,P,θ,g,hmatch,hg,hc,ht,he,hb⟩ := hmp
    have hp : 0 < m := by
      rw [ht]
      exact Finset.sum_pos (fun i _ => P.mass_pos i)
        ⟨⟨0,hk⟩,Finset.mem_univ _⟩
    have hsq : Real.sqrt (e^2+b^2) = m := by rw [he,hb,squares,Real.sqrt_sq hp.le]
    have hz : Δ₁ m e b 0 = 0 := by unfold Δ₁; rw [hsq]; ring
    exact ⟨out,ho,k,hk,hends,e,b,m,scale,0,D,hch,hm,hp,le_rfl,hz.ge,
      Or.inr ⟨hk2,P,θ,g,hmatch,hg,hc,ht,rfl,hsq,hz⟩⟩

theorem distinct_centres_fixed_mass (k : ℕ) (hk : 0 < k) (m : ℝ) (hm : 0 < m) :
    ∃ P : MPCenters k, (∑ i, P.mass i) = m := by
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  let P : MPCenters k := {
    center := fun i _ => (i.val : ℝ)
    mass := fun _ => m/k
    mass_pos := fun _ => div_pos hm hkr
    distinct := by
      intro i j hij
      have hi : (i.val : ℝ) = j.val := congrFun hij 0
      apply Fin.ext
      exact_mod_cast hi }
  refine ⟨P, ?_⟩
  change ∑ _ : Fin k, m/(k:ℝ) = m
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel₀ _ hkr.ne'

#print axioms from_statement
#print axioms distinct_centres_fixed_mass
end
end EMClassification.C30RAudit
