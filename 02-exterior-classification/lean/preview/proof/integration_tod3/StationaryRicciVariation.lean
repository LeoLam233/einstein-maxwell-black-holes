import integration_tod3.StationaryConnectionVariation

/-! C30R L3111–3124. The signed Ricci residual after removing the
stationary rank-one pullback. The formulas here use the covariant
jets of the same g', and contract with its full (not diagonal) inverse. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def innerMixed (G K B : Cov₂) (b c : I) : ℝ :=
  ∑ i,K b i*raise G (B c) i

def fullInner (G K B : Cov₂) : ℝ :=
  ∑ i,∑ j,K i j*(∑ a,G i a*raise G (B a) j)

def swappedTerms (G Y B : Cov₂) (b c : I) : ℝ :=
  (∑ i, (raise G (Y b) i*B i c+Y i c*raise G (B b) i+
        raise G (Y c) i*B i b+Y i b*raise G (B c) i))/2

theorem raised_pair_swap (G : Cov₂) (v w : Cov) (hG : ∀ i j,G i j=G j i) :
    (∑ i,raise G v i*w i) = ∑ i,v i*raise G w i := by
  unfold raise
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hG j i]
  ring

theorem actual_remaining_ricci_terms (G Y B : Cov₂) (b c : I)
    (hG : ∀ i j,G i j=G j i)
    (KY : ∀ i j,Y i j= -Y j i) (KB : ∀ i j,B i j= -B j i) :
    swappedTerms G Y B b c =
    -(innerMixed G (fun i j=>2*Y i j) B b c+
      innerMixed G (fun i j=>2*Y i j) B c b)/2 := by
  have R (u v : I) : (∑ i,raise G (Y u) i*B i v)= -(innerMixed G Y B u v) := calc
    _ = ∑ i,raise G (Y u) i*(-B v i) := by
      apply Finset.sum_congr rfl; intro i _; rw [KB i v]
    _ = -(∑ i,raise G (Y u) i*B v i) := by simp only [mul_neg,Finset.sum_neg_distrib]
    _ = _ := congrArg Neg.neg (raised_pair_swap G (Y u) (B v) hG)
  have Q (u v : I) : (∑ i,Y i v*raise G (B u) i)= -(innerMixed G Y B v u) := calc
    _ = ∑ i,(-Y v i)*raise G (B u) i := by
      apply Finset.sum_congr rfl; intro i _; rw [KY i v]
    _ = _ := by simp only [neg_mul,Finset.sum_neg_distrib,innerMixed]
  have H (u v : I) : innerMixed G (fun i j=>2*Y i j) B u v = 2*innerMixed G Y B u v := by
    unfold innerMixed
    simp only [mul_assoc,Finset.mul_sum]
  unfold swappedTerms
  simp only [Finset.sum_add_distrib,R,Q,H]
  ring

def divergenceTerms (G Y Z : Cov₂) (T : Cov) (DS : I→Cov₂)
    (b c : I) : ℝ :=
  ∑ i,(T i*DS i b c+raise G (Y b) i*Z i c+raise G (Y c) i*Z i b+
    (Y i c*raise G (exd Z b) i+Y i b*raise G (exd Z c) i)/2)
def rankOneRicciSlot (RT ζ : Cov) (b c : I) : ℝ := RT b*ζ c+RT c*ζ b

theorem actual_divergence_cancels_S (G Y Z : Cov₂) (T ζ RT : Cov) (DS : I→Cov₂)
    (b c : I) (hG : ∀ i j,G i j=G j i) (hK : ∀ i j,Y i j= -Y j i)
    (invariantS : (∑ i,T i*DS i b c)=
       -(∑ i, (raise G (Y b) i*halfsym Z i c+
                    raise G (Y c) i*halfsym Z i b))) :
    rankOneRicciSlot RT ζ b c+divergenceTerms G Y Z T DS b c -
      rankOneRicciSlot RT ζ b c =
      -(innerMixed G (fun i j=>2*Y i j) (exd Z) b c+
        innerMixed G (fun i j=>2*Y i j) (exd Z) c b)/2 := by
  have Bsk (i j : I) : exd Z i j= -exd Z j i := by unfold exd; ring
  rw [← actual_remaining_ricci_terms G Y (exd Z) b c hG hK Bsk]
  have Sp (i j : I) : Z i j=halfsym Z i j+exd Z i j/2 := by unfold halfsym exd; ring
  unfold divergenceTerms swappedTerms
  have S (u v : I) :
      (∑ i,raise G (Y u) i*Z i v)=
      (∑ i,raise G (Y u) i*halfsym Z i v)+
        (∑ i,raise G (Y u) i*exd Z i v)/2 := by
    rw [←tod_sum_div,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    nth_rewrite 1 [Sp i v]
    ring
  simp only [Finset.sum_add_distrib,tod_sum_div] at invariantS ⊢
  rw [invariantS,S,S]
  ring

def contractedGradKilling (G Y B : Cov₂) : ℝ :=
  ∑ i,∑ j,G i j*(∑ a, raise G (Y j) a*B a i)

theorem actual_sigma_trace (G Y B : Cov₂) (hs : ∀ a i,G a i=G i a)
    (hb : ∀ a i,B a i = -B i a) :
    contractedGradKilling G Y B = -fullInner G (fun i j=>2*Y i j) B/2 := by
  have core (i j : I) : (∑ a,raise G (Y j) a*B a i)=-(∑ u,Y j u*raise G (B i) u) := calc
    _ = ∑ a,raise G (Y j) a*(-B i a) := by
      apply Finset.sum_congr rfl; intro a _; rw [hb a i]
    _ = -(∑ a,raise G (Y j) a*B i a) := by simp only [mul_neg,Finset.sum_neg_distrib]
    _ = _ := congrArg Neg.neg (raised_pair_swap G (Y j) (B i) hs)
  have he : (∑ i,∑ j,G i j*(∑ u,Y j u*raise G (B i) u))=fullInner G Y B := by
    unfold fullInner
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro i _
    rw [hs i j]
    ring
  have hscale : fullInner G (fun i j=>2*Y i j) B=2*fullInner G Y B := by
    unfold fullInner
    simp only [mul_assoc,Finset.mul_sum]
  simp only [contractedGradKilling,core,mul_neg,Finset.sum_neg_distrib,he,hscale]
  ring


theorem manuscript_true_ricci_variation (G g Y Z : Cov₂) (T ζ RT : Cov) (DS : I→Cov₂)
    (b c : I) (ds lap : ℝ)
    (hG : ∀ i j,G i j=G j i) (hK : ∀ i j,Y i j= -Y j i)
    (invariantS : (∑ i,T i*DS i b c)=
       -(∑ i, (raise G (Y b) i*halfsym Z i c+
                    raise G (Y c) i*halfsym Z i b)))
    (traceGrad : lap=contractedGradKilling G Y (exd Z)) :
    rankOneRicciSlot RT ζ b c+divergenceTerms G Y Z T DS b c+
      (-ds-lap/2*g b c)-(-ds)-rankOneRicciSlot RT ζ b c =
      -(innerMixed G (fun i j=>2*Y i j) (exd Z) b c+
        innerMixed G (fun i j=>2*Y i j) (exd Z) c b)/2+
          fullInner G (fun i j=>2*Y i j) (exd Z)/4*g b c := by
  have hB (i j : I) : exd Z i j= -exd Z j i := by unfold exd; ring
  rw [traceGrad, actual_sigma_trace G Y (exd Z) hG hB]
  linear_combination actual_divergence_cancels_S G Y Z T ζ RT DS b c hG hK invariantS

#print axioms raised_pair_swap
#print axioms actual_remaining_ricci_terms
#print axioms actual_divergence_cancels_S
#print axioms actual_sigma_trace
#print axioms manuscript_true_ricci_variation
end
end EMClassification.Tod3.StationaryRicci

