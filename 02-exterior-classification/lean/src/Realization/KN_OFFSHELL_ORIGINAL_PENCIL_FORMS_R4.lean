import TOD2_REALIZATION_KN_OFFSHELL_COMPLEX_ROOT_DATA_R3

/-! The actual (tau,r,x,phi) chart used in the C30R converse:
x=cos(theta) on its off-axis portion. All coefficients below use
one true u, eta, xi and the same T = partial_tau. -/
namespace EMClassification.KNConverse
noncomputable section
set_option autoImplicit false

abbrev KIx := Fin 4
abbrev KOne := KIx→ℂ
abbrev KTwo := KIx→KIx→ℂ

def knCot (i:KIx) : KOne := fun j=>if j=i then 1 else 0
def knWedge (u v:KOne) : KTwo := fun i j=>u i*v j-u j*v i
def knEta (a x:ℝ) : KOne :=
  fun i=>knCot 0 i-(a:ℂ)*((1-x^2:ℝ):ℂ)*knCot 3 i
def knXi (r a:ℝ) : KOne :=
  fun i=>((r^2+a^2:ℝ):ℂ)*knCot 3 i-(a:ℂ)*knCot 0 i
def knSigmaC (r a x:ℝ) : ℂ := ((r^2+a^2*x^2:ℝ):ℂ)
def knPencil (r a x:ℝ) : KTwo :=
  fun i j=>(knNormalizedComplexInv r a x)^2*
    (knWedge (knCot 1) (knEta a x) i j-Complex.I*knWedge (knCot 2) (knXi r a) i j)
def knPotentialOne (r a x:ℝ) : KOne :=
  fun i=>-knNormalizedComplexInv r a x*knEta a x i-Complex.I*(x:ℂ)*knCot 3 i

/-- Exact directional product jet of the potential, after replacing
dU by its two actual directional derivatives. -/
def knPotentialOneJet (r a x:ℝ) : KTwo := fun i j=>
  (knNormalizedComplexInv r a x)^2*(knCot 1 i+Complex.I*(a:ℂ)*knCot 2 i)*knEta a x j-
    (2*(a:ℂ)*(x:ℂ)*knNormalizedComplexInv r a x+Complex.I)*knCot 2 i*knCot 3 j

theorem kn_offshell_original_eta_xi_read_same_sigma (r a x:ℝ) (i:KIx) :
    knXi r a i+(a:ℂ)*knEta a x i=knSigmaC r a x*knCot 3 i := by
  unfold knXi knEta knSigmaC
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_one]
  ring

theorem kn_offshell_original_pencil_is_actual_exterior_jet
    (r a x:ℝ) (r0:0<r) (i j:KIx) :
    knPotentialOneJet r a x i j-knPotentialOneJet r a x j i=knPencil r a x i j := by
  have U := kn_offshell_original_complex_potential_identity r a x r0
  change _+Complex.I=Complex.I*knSigmaC r a x*(knNormalizedComplexInv r a x)^2 at U
  have X (k:KIx) : knXi r a k=knSigmaC r a x*knCot 3 k-(a:ℂ)*knEta a x k :=
    eq_sub_of_add_eq (kn_offshell_original_eta_xi_read_same_sigma r a x k)
  unfold knPotentialOneJet knPencil knWedge
  rw [U,X i,X j]
  ring

theorem kn_offshell_original_pencil_contracts_to_dU
    (r a x:ℝ) (j:KIx) :
    knPencil r a x 0 j=-(knNormalizedComplexInv r a x)^2*
      (knCot 1 j+Complex.I*(a:ℂ)*knCot 2 j) := by
  unfold knPencil knWedge knEta knXi knCot
  simp
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_offshell_original_eta_xi_read_same_sigma
#print axioms EMClassification.KNConverse.kn_offshell_original_pencil_is_actual_exterior_jet
#print axioms EMClassification.KNConverse.kn_offshell_original_pencil_contracts_to_dU
