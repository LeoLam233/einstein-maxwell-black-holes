import TOD2_NORM_ACTUAL_GAUSS_HAMILTONIAN_SPATIAL
import TOD2_NORM_ACTUAL_STRESS_PULLBACK_R3
import TOD2_NORM_HAMILTONIAN_TRACE_R2

/-! C30R L347: the Hamiltonian constraint estimate lives on
the same original cut of the same Einstein–Maxwell solution,
with the physical normal and actual Faraday form. -/
namespace EMClassification
open Set Filter Function Matrix
open scoped Matrix BigOperators ContDiff Topology Manifold
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 4200
local notation "E" => SpaceModel
local notation "F" => SpaceTimeModel

theorem norm_original_actual_hamiltonian_with_Faraday
    (G FF : Cov2) (j N : E→F) (L : E→E→E→E) (K : E→E→E→ℝ)
    (x : E) (M : MetricConnectionAt G (j x))
    (near : ∀ᶠ z in 𝓝 (j x),MetricConnectionAt G z)
    (eq : EinsteinMaxwellAt G FF (j x))
    (alt : ∀a b,FF (j x) a b= -FF (j x) b a)
    (hj : ContDiffAt ℝ (2+1) j x) (hN : DifferentiableAt ℝ N x)
    (hL : ∀U V,DifferentiableAt ℝ (fun y=>L y U V) x)
    (hK : ∀U V,DifferentiableAt ℝ (fun y=>K y U V) x)
    (split : ∀ᶠ y in 𝓝 x,∀U V,immersionSecond G j y U V=
      (fderiv ℝ j y) (L y U V)+K y U V • N y)
    (orth : ∀ᶠ y in 𝓝 x,∀U,chartB G (j y) (N y) (fderiv ℝ j y U)=0)
    (unit : ∀ᶠ y in 𝓝 x,chartB G (j y) (N y) (N y)= -1)
    (Ksym : ∀u v,K x u v=K x v u)
    (u : Ix3→E)
    (ortho : ∀a b,chartB G (j x) (Fin.cases (N x) (fun i=>(fderiv ℝ j x) (u i)) a)
      (Fin.cases (N x) (fun i=>(fderiv ℝ j x) (u i)) b)=normDFrame a b) :
    let J := fderiv ℝ j x
    let e : Ix4→F := Fin.cases (N x) (fun i=>J (u i))
    let AF := normFramePullMat (normFrameRows e) (FF (j x))
    let S (i k : Ix3) := chartB G (j x) (J (normCutIntrinsicR L x (u i) (u k) (u k))) (J (u i))
    (∑a,∑b,(AF a b)^2)=(∑i,∑k,S i k)+(∑i,K x (u i) (u i))^2-
      (∑i,∑k,(K x (u i) (u k))^2) := by
  intro J e AF S
  let R := normActualHamiltonianCurvature G (j x) e
  let Ric := normActualHamiltonianRicci G (j x) e
  have U := norm_cut_ricci_tracefree_and_maxwell_energy e eq ortho alt
  change (-(Ric 0 0)+(∑i:Ix3,Ric i.succ i.succ)=0) ∧
    2*Ric 0 0=∑a,∑b,(AF a b)^2 at U
  have key (a b : Ix3) : R a.succ b.succ a.succ b.succ=
      S a b+K x (u a) (u a)*K x (u b) (u b)-K x (u a) (u b)*K x (u b) (u a) := by
    have z := norm_actual_cut_Gauss_Hamiltonian_slots G j N L K x M hj hN hL hK
      split orth unit u a b a b
    change R a.succ b.succ a.succ b.succ=
      S a b+K x (u b) (u b)*K x (u a) (u a)-K x (u a) (u b)*K x (u b) (u a) at z
    rw [z]
    ring
  exact U.2.symm.trans (norm_cut_hamiltonian_trace_from_gauss R Ric _ S
    (norm_actual_hamiltonian_ricci_diagonal M near e ortho)
    (norm_actual_hamiltonian_curvature_0000 G (j x) e)
    (norm_actual_hamiltonian_curvature_exchange M near e)
    U.1 (fun i j=>Ksym (u i) (u j)) key)

theorem norm_original_Faraday_Ricci_from_same_cut_constraint
    {G FF : Cov2} {x : F} (e : Ix4→F) (eq : EinsteinMaxwellAt G FF x)
    (ortho : ∀i j,chartB G x (e i) (e j)=normDFrame i j)
    (K S : Ix3→Ix3→ℝ) (A B : ℝ) (B0 : 0≤B)
    (Rₕ : ∀i j, |S i j|≤A) (Kv : ∀i j,|K i j|≤B)
    (constraint : let AF := normFramePullMat (normFrameRows e) (FF x)
      (∑i,∑j,(AF i j)^2)=(∑i,∑j,S i j)+(∑i,K i i)^2-(∑i,∑j,(K i j)^2)) :
    let AF := normFramePullMat (normFrameRows e) (FF x)
    (∀i j,|AF i j|≤Real.sqrt (9*(A+B^2))) ∧
    (∀i j,|normActualHamiltonianRicci G x e i j|≤144*(A+B^2)) := by
  intro AF
  let BF : Cov2 := fun _=>AF
  have sq (i j : Ix4) : (AF i j)^2≤9*(A+B^2) :=
    norm_cut_hamiltonian_maxwell_slot_price AF K S A B B0 Rₕ Kv constraint i j
  have H : 0≤9*(A+B^2) := (sq_nonneg _).trans (sq 0 0)
  constructor
  · intro i j
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs,Real.sq_sqrt H]
    exact sq i j
  · intro i j
    have g : normActualHamiltonianRicci G x e i j=2*emStress normFlatFrame BF x i j :=
      norm_actual_Einstein_frame_stress e eq ortho i j
    rw [g,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have z := norm_frame_actual_stress_price BF x sq i j
    linarith only [z]

end
end EMClassification
#print axioms EMClassification.norm_original_actual_hamiltonian_with_Faraday
#print axioms EMClassification.norm_original_Faraday_Ricci_from_same_cut_constraint
