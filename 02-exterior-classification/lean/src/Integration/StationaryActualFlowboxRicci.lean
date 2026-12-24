import integration_tod3.StationaryCovariantProducts
import EINSTEIN_MAXWELL

/-! Work on a genuine stationary flowbox, where the fixed
generator has components ∂_0. In that chart the Killing and
Ricci contraction steps of L3111–3117 are directly checked
against the actual Γ, metric compatibility, and written Ricci. -/
namespace EMClassification.Tod3.StationaryRicci
open scoped BigOperators
noncomputable section

def stationTime : Cov := fun i=>if i=0 then 1 else 0
def stationaryLowerTime (g : Cov₂) : Cov := fun j=>g 0 j
def stationaryGradTime (Γ : Conn) : I→I→ℝ := fun a b=>Γ a b 0
def stationaryGradLowerTime (g : Cov₂) (Γ : Conn) : Cov₂ :=
  fun b c=>∑ i,Γ i b 0*g i c

theorem actual_stationary_y_gradient (g : Cov₂) (dg : I→Cov₂) (Γ : Conn)
    (metric : ∀ d i j,dg d i j=∑ k,(Γ k d i*g k j+Γ k d j*g i k)) (b c : I) :
    covDOne Γ (stationaryLowerTime g) (fun d i=>dg d 0 i) b c =
      stationaryGradLowerTime g Γ b c := by
  unfold covDOne stationaryLowerTime stationaryGradLowerTime
  change dg b 0 c-(∑ k,Γ k b c*g 0 k)=_
  rw [metric,Finset.sum_add_distrib]
  ring

theorem actual_stationary_time_Killing (g : Cov₂) (dg : I→Cov₂) (Γ : Conn)
    (metric : ∀ d i j,dg d i j=∑ k,(Γ k d i*g k j+Γ k d j*g i k))
    (stationary : ∀ b c,dg 0 b c=0)
    (symm : ∀ b c,g b c=g c b)
    (torsion : ∀ a b c,Γ a b c=Γ a c b) (b c : I) :
    stationaryGradLowerTime g Γ b c= -stationaryGradLowerTime g Γ c b := by
  have h := metric 0 b c
  rw [stationary b c,Finset.sum_add_distrib] at h
  unfold stationaryGradLowerTime
  have r₁ : (∑ k,Γ k 0 b*g k c)=(∑ k,Γ k b 0*g k c) := by
    apply Finset.sum_congr rfl; intro k _; rw [torsion k 0 b]
  have r₂ : (∑ k,Γ k 0 c*g b k)=(∑ k,Γ k c 0*g k b) := by
    apply Finset.sum_congr rfl; intro k _; rw [torsion k 0 c,symm b k]
  rw [r₁,r₂] at h
  linarith only [h]

theorem actual_stationary_raised_Killing_divergence (G Y : Cov₂)
    (symInv : ∀ i j,G i j=G j i) (skY : ∀ i j,Y i j= -Y j i)
    (Γ : Conn) (liftY : ∀ i b,stationaryGradTime Γ i b=raise G (Y b) i) :
    (∑ i,stationaryGradTime Γ i i)=0 := by
  simp only [liftY]
  exact symmetric_skew_trace_zero G Y symInv skY

theorem actual_stationary_gradT_Ricci (g : Cov2) (x : SpaceTimeModel) (b : I)
    (torsion : ∀ a b c,christoffel g x a b c=christoffel g x a c b)
    (staticΓ : ∀ a b c,chartPartial (fun y=>christoffel g y a b c) x 0=0) :
    (∑ i,covDEndomorphism (fun a p q=>christoffel g x a p q)
      (stationaryGradTime (fun a p q=>christoffel g x a p q))
      (fun d a p=>chartPartial (fun y=>christoffel g y a p 0) x d) i i b) =
        ricci g x b 0 := by
  let Γ : Conn := fun a p q=>christoffel g x a p q
  have swap : (∑ i,∑ k,Γ k i b*Γ i k 0)=(∑ i,∑ k,Γ i 0 k*Γ k b i) := by
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    change christoffel g x k i b*christoffel g x i k 0=
      christoffel g x i 0 k*christoffel g x k b i
    rw [torsion k i b,torsion i k 0]
    ring
  unfold covDEndomorphism stationaryGradTime ricci
  simp only [staticΓ,sub_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [show (∑ i,∑ k,christoffel g x k i b*christoffel g x i k 0)=_ from swap]

theorem actual_stationary_invariant_S_cancel (Γ : Conn) (T : Cov) (S G Y : Cov₂)
    (dS : I→Cov₂) (b c : I)
    (hT : T=stationTime) (staticS : dS 0 b c=0)
    (torsion : ∀ a b c,Γ a b c=Γ a c b)
    (liftY : ∀ i b,Γ i b 0=raise G (Y b) i) :
    (∑ i,T i*covDTwo Γ S dS i b c)=
      -(∑ i,(raise G (Y b) i*S i c+raise G (Y c) i*S b i)) := by
  rw [hT]
  simp only [stationTime,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  unfold covDTwo
  rw [staticS,zero_sub]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  rw [torsion k 0 b,torsion k 0 c,liftY k b,liftY k c]

#print axioms actual_stationary_y_gradient
#print axioms actual_stationary_time_Killing
#print axioms actual_stationary_raised_Killing_divergence
#print axioms actual_stationary_gradT_Ricci
#print axioms actual_stationary_invariant_S_cancel
end
end EMClassification.Tod3.StationaryRicci

