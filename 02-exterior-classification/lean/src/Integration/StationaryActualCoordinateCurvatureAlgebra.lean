import EINSTEIN_MAXWELL
import Mathlib.Tactic.NoncommRing

/-! Matrix algebra for the true coordinate change of curvature.
J is the old-by-new Jacobian, R its inverse. The algebra keeps
the differentiated frame correction, so no affine change of
coordinates is assumed. -/
namespace EMClassification.Tod3.ChartCovariance
open scoped BigOperators
noncomputable section

abbrev Mat := Matrix Ix4 Ix4 ℝ

def gaugeΓ (J R C U : Mat) : Mat := R*C*J+R*U

def gaugeΓJet (J R _Ci Cj Ui Uj DᵢCⱼ Vᵢⱼ : Mat) : Mat :=
  -(R*Ui*R)*Cj*J+R*DᵢCⱼ*J+R*Cj*Ui-(R*Ui*R)*Uj+R*Vᵢⱼ

theorem gaugeΓ_product (J R Ci Cj Ui Uj : Mat) (h : J*R=1) :
    gaugeΓ J R Ci Ui*gaugeΓ J R Cj Uj=
      R*Ci*Cj*J+R*Ci*Uj+R*Ui*R*Cj*J+R*Ui*R*Uj := by
  have p : (R*Ci*J)*(R*Cj*J)=R*Ci*Cj*J := calc
    _ = R*Ci*(J*R)*Cj*J := by noncomm_ring
    _ = _ := by rw [h,mul_one]
  have q : (R*Ci*J)*(R*Uj)=R*Ci*Uj := calc
    _ = R*Ci*(J*R)*Uj := by noncomm_ring
    _ = _ := by rw [h,mul_one]
  unfold gaugeΓ
  rw [mul_add,add_mul,add_mul,p,q]
  noncomm_ring

theorem actual_gauge_change_curvature
    (J R Ci Cj Ui Uj DᵢCⱼ DⱼCᵢ Vᵢⱼ Vⱼᵢ : Mat) (h : J*R=1) (v : Vᵢⱼ=Vⱼᵢ) :
    gaugeΓJet J R Ci Cj Ui Uj DᵢCⱼ Vᵢⱼ-gaugeΓJet J R Cj Ci Uj Ui DⱼCᵢ Vⱼᵢ+
      gaugeΓ J R Ci Ui*gaugeΓ J R Cj Uj-gaugeΓ J R Cj Uj*gaugeΓ J R Ci Ui =
        R*(DᵢCⱼ-DⱼCᵢ+Ci*Cj-Cj*Ci)*J := by
  rw [gaugeΓ_product J R Ci Cj Ui Uj h,gaugeΓ_product J R Cj Ci Uj Ui h,v]
  unfold gaugeΓJet
  noncomm_ring

def connectionSlots (g : Cov2) (x : SpaceTimeModel) (j : Ix4) : Mat :=
  Matrix.of (fun a b=>christoffel g x a j b)

def actualCurvatureSlots (g : Cov2) (x : SpaceTimeModel) (i j : Ix4) : Mat :=
  Matrix.of (fun a b=>
     chartPartial (fun y=>connectionSlots g y j a b) x i-
       chartPartial (fun y=>connectionSlots g y i a b) x j)+
    connectionSlots g x i*connectionSlots g x j-connectionSlots g x j*connectionSlots g x i

theorem actual_Ricci_is_curvature_trace (g : Cov2) (x : SpaceTimeModel) (i j : Ix4)
    (torsion : ∀ y a b c,christoffel g y a b c=christoffel g y a c b) :
    ricci g x i j = ∑ k,actualCurvatureSlots g x k j k i := by
  unfold ricci actualCurvatureSlots
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.of_apply,Matrix.mul_apply,connectionSlots]
  apply Finset.sum_congr rfl; intro k _
  have h₁ : (fun y=>christoffel g y k i j)=(fun y=>christoffel g y k j i) :=
    funext (fun y=>torsion y k i j)
  have h₂ : (fun y=>christoffel g y k i k)=(fun y=>christoffel g y k k i) :=
    funext (fun y=>torsion y k i k)
  rw [h₁,h₂,Finset.sum_sub_distrib]
  have A : (∑ l,christoffel g x k k l*christoffel g x l i j)=
      ∑ l,christoffel g x k k l*christoffel g x l j i := by
    apply Finset.sum_congr rfl; intro l _
    rw [torsion x l i j]
  have B : (∑ l,christoffel g x k j l*christoffel g x l i k)=
      ∑ l,christoffel g x k j l*christoffel g x l k i := by
    apply Finset.sum_congr rfl; intro l _
    rw [torsion x l i k]
  rw [A,B]
  ring

def pulledCurvatureSlots (J R : Mat) (C : Ix4→Ix4→Mat) (i j : Ix4) : Mat :=
  R*(∑ a,∑ b,(J a i*J b j) • C a b)*J

theorem actual_pulled_curvature_Ricci_trace (J R : Mat) (C : Ix4→Ix4→Mat)
    (h : J*R=1) (i j : Ix4) :
    (∑ k,pulledCurvatureSlots J R C k j k i)=
      (J.transpose*Matrix.of (fun a b=>∑ c,C c b c a)*J) i j := by
  have contraction (a : Ix4) (M : Mat) :
      (∑ k,J a k*(R*M*J) k i)=(M*J) a i := by
    change (J*(R*M*J)) a i=(M*J) a i
    have e : J*(R*M*J)=(J*R)*M*J := by noncomm_ring
    rw [h,one_mul] at e
    exact congrArg (fun P : Mat=>P a i) e
  have expand (k : Ix4) :
      pulledCurvatureSlots J R C k j k i=
        ∑ a,∑ b,J b j*(J a k*(R*C a b*J) k i) := by
    unfold pulledCurvatureSlots
    simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,mul_smul_comm,smul_mul_assoc,
      Matrix.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    ring
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    (∑ a,∑ k,∑ b,J b j*(J a k*(R*C a b*J) k i))=
      ∑ a,∑ b,J b j*(C a b*J) a i := by
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [←Finset.mul_sum,contraction a (C a b)]
    _ = (J.transpose*Matrix.of (fun a b=>∑ c,C c b c a)*J) i j := by
      simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _
      ring

#print axioms actual_gauge_change_curvature
#print axioms actual_Ricci_is_curvature_trace
#print axioms actual_pulled_curvature_Ricci_trace
end
end EMClassification.Tod3.ChartCovariance

