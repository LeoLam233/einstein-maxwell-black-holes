import integration_tod3.StationaryConnectionVariation

/-! Variation of the actual chart Ricci expression. The lower-index
torsion symmetry of both the connection and its derivative is used
rather than silently replacing a coordinate derivative by ∇. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

abbrev Conn := I→I→I→ℝ
abbrev ConnJet := I→Conn

def covDConnection (Γ J : Conn) (DJ : ConnJet) (d a b c : I) : ℝ :=
  DJ d a b c+(∑ u,(Γ a d u*J u b c-Γ u d b*J a u c-Γ u d c*J a b u))

def coordinateRicciJet (Γ J : Conn) (DJ : ConnJet) (b c : I) : ℝ :=
  ∑ i,(DJ i i b c-DJ c i b i+
    ∑ a,(J i i a*Γ a b c+Γ i i a*J a b c-J i c a*Γ a b i-Γ i c a*J a b i))

theorem actual_ricciJet_covariant (Γ J : Conn) (DJ : ConnJet) (b c : I)
    (torsion : ∀ i j k,Γ i j k=Γ i k j) (torsionJet : ∀ i j k,J i j k=J i k j) :
    coordinateRicciJet Γ J DJ b c=
      ∑ i,(covDConnection Γ J DJ i i b c-covDConnection Γ J DJ c i b i) := by
  have swap :
      (∑ i,∑ a, Γ a i b*J i a c)=(∑ i,∑ a,J i c a*Γ a b i) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro a _
    rw [torsion a i b,torsionJet i a c]
    ring
  have plus :
      (∑ i,∑ a,Γ a c b*J i a i)=(∑ i,∑ a,J i i a*Γ a b c) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro a _
    rw [torsion a c b,torsionJet i a i]
    ring
  have eq :
      (∑ i,∑ a,Γ a i c*J i b a)=(∑ i,∑ a,Γ a c i*J i b a) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro a _
    rw [torsion a i c]
  unfold coordinateRicciJet covDConnection
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,swap,plus,eq]
  ring

#print axioms actual_ricciJet_covariant
end
end EMClassification.Tod3.StationaryRicci

