import integration_tod3.StationaryCovariantProducts
import integration_tod3.StationaryRicciVariation

/-! Exact covariant divergence of the four terms in C30R's
mixed connection variation. It retains div(T), Ric(T), and the
co-closure terms until the actual Killing/Maxwell receipts are
inserted, rather than dropping those terms as gauge choices. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def mixedShape (M N P : Conn) : Conn :=
  fun a b c=>M a b c+N a b c+N a c b+(P a b c+P a c b)/2

def mixedShapeJet (M N P : ConnJet) : ConnJet :=
  fun d a b c=>M d a b c+N d a b c+N d a c b+(P d a b c+P d a c b)/2

theorem actual_covariant_mixedShape (Γ M N P : Conn) (dM dN dP : ConnJet) (d a b c : I) :
    covDConnection Γ (mixedShape M N P) (mixedShapeJet dM dN dP) d a b c =
      covDConnection Γ M dM d a b c+covDConnection Γ N dN d a b c+
      covDConnection Γ N dN d a c b+
      (covDConnection Γ P dP d a b c+covDConnection Γ P dP d a c b)/2 := by
  unfold covDConnection mixedShape mixedShapeJet
  have h (k : I) :
    Γ a d k*(M k b c+N k b c+N k c b+(P k b c+P k c b)/2)
    -Γ k d b*(M a k c+N a k c+N a c k+(P a k c+P a c k)/2)
    -Γ k d c*(M a b k+N a b k+N a k b+(P a b k+P a k b)/2) =
    (Γ a d k*M k b c-Γ k d b*M a k c-Γ k d c*M a b k)+
    (Γ a d k*N k b c-Γ k d b*N a k c-Γ k d c*N a b k)+
    (Γ a d k*N k c b-Γ k d c*N a k b-Γ k d b*N a c k)+
    ((Γ a d k*P k b c-Γ k d b*P a k c-Γ k d c*P a b k)+
    (Γ a d k*P k c b-Γ k d c*P a k b-Γ k d b*P a c k))/2 := by ring
  simp only [h,Finset.sum_add_distrib,tod_sum_div]
  ring

theorem actual_rank_mixed_divergence
    (Γ : Conn) (T ζ y : Cov) (dT dζ dy : I→Cov)
    (S : Cov₂) (dS : I→Cov₂) (gradT raiseB : I→I→ℝ)
    (dgradT draiseB : I→I→I→ℝ) (b c : I) :
    (∑ i,covDConnection Γ
      (mixedShape (vectorTensorSlot T S) (endomorphismOneSlot gradT ζ) (endomorphismOneSlot raiseB y))
      (mixedShapeJet (vectorTensorJet T dT S dS)
        (endomorphismOneJet gradT dgradT ζ dζ) (endomorphismOneJet raiseB draiseB y dy))
      i i b c) =
    (∑ i,covDContravector Γ T dT i i)*S b c+
    (∑ i,T i*covDTwo Γ S dS i b c)+
    (∑ i,covDEndomorphism Γ gradT dgradT i i b)*ζ c+
    (∑ i,covDEndomorphism Γ gradT dgradT i i c)*ζ b+
    (∑ i,(gradT i b*covDOne Γ ζ dζ i c+gradT i c*covDOne Γ ζ dζ i b))+
    ((∑ i,covDEndomorphism Γ raiseB draiseB i i b)*y c+
      (∑ i,covDEndomorphism Γ raiseB draiseB i i c)*y b)/2+
    (∑ i,((raiseB i b*covDOne Γ y dy i c+raiseB i c*covDOne Γ y dy i b)/2)) := by
  simp only [actual_covariant_mixedShape,actual_covD_vector_tensor_product,
    actual_covD_endomorphism_one_product,Finset.sum_add_distrib,tod_sum_div,← Finset.sum_mul]
  ring

theorem actual_rank_mixed_divergence_Killing_Maxwell
    (Γ : Conn) (T ζ y RT : Cov) (dT dζ dy : I→Cov)
    (S Y Z G : Cov₂) (dS : I→Cov₂) (gradT raiseB : I→I→ℝ)
    (dgradT draiseB : I→I→I→ℝ) (b c : I)
    (divT : (∑ i,covDContravector Γ T dT i i)=0)
    (RicT : ∀ b,(∑ i,covDEndomorphism Γ gradT dgradT i i b)=RT b)
    (noCurrent : ∀ b,(∑ i,covDEndomorphism Γ raiseB draiseB i i b)=0)
    (yRead : ∀ i c,covDOne Γ y dy i c=Y i c)
    (ζRead : ∀ i c,covDOne Γ ζ dζ i c=Z i c)
    (gRead : ∀ i b,gradT i b=raise G (Y b) i)
    (BRead : ∀ i b,raiseB i b=raise G (exd Z b) i) :
    (∑ i,covDConnection Γ
      (mixedShape (vectorTensorSlot T S) (endomorphismOneSlot gradT ζ) (endomorphismOneSlot raiseB y))
      (mixedShapeJet (vectorTensorJet T dT S dS)
        (endomorphismOneJet gradT dgradT ζ dζ) (endomorphismOneJet raiseB draiseB y dy))
      i i b c) =
    rankOneRicciSlot RT ζ b c+divergenceTerms G Y Z T (covDTwo Γ S dS) b c := by
  rw [actual_rank_mixed_divergence Γ T ζ y dT dζ dy S dS gradT raiseB dgradT draiseB b c]
  simp only [divT,RicT,noCurrent,yRead,ζRead,gRead,BRead,zero_mul,zero_add,zero_div,add_zero]
  unfold rankOneRicciSlot divergenceTerms
  simp only [Finset.sum_add_distrib,tod_sum_div]
  have comm (u v : I) : (∑ i,raise G (exd Z u) i*Y i v)=(∑ i,Y i v*raise G (exd Z u) i) :=
    Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  rw [comm,comm]
  ring

#print axioms actual_covariant_mixedShape
#print axioms actual_rank_mixed_divergence
#print axioms actual_rank_mixed_divergence_Killing_Maxwell
end
end EMClassification.Tod3.StationaryRicci

