import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic
open Set Filter Function
open scoped Topology ContDiff
namespace EMClassification.C30RSeatEnds
noncomputable section
set_option maxHeartbeats 0
local notation "Y" => ℝ×ℝ
local notation "B" => (Y →L[ℝ] Y →L[ℝ] ℝ)
def nativeFirstAngularAxis:Y:=(1,0)
def nativeSecondAngularAxis:Y:=(0,1)
theorem nativeAngularAxisRead (v:Y):v=v.1 • nativeFirstAngularAxis+v.2 • nativeSecondAngularAxis:=by
  apply Prod.ext <;> simp [nativeFirstAngularAxis,nativeSecondAngularAxis]
theorem nativeLinearAngularRead {Z:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z] (L:Y→L[ℝ]Z)(v:Y):
    L v=v.1 • L nativeFirstAngularAxis+v.2 • L nativeSecondAngularAxis:=by
  conv_lhs=>rw [nativeAngularAxisRead v]
  rw [map_add,map_smul,map_smul]

local notation "e₁" => nativeFirstAngularAxis
local notation "e₂" => nativeSecondAngularAxis

def nativeAngularMatrixDet (G:B):ℝ:=G e₁ e₁*G e₂ e₂-G e₁ e₂*G e₂ e₁
theorem the_genuine_positive_angular_gram_has_nonzero_native_matrix_determinant
    (G:B)(positive:∀v:Y,v≠0→0<G v v):nativeAngularMatrixDet G≠0:=by
  intro z
  have a:0<G e₁ e₁:=positive e₁ (by simp [nativeFirstAngularAxis])
  let u:Y:=(-G e₂ e₁,G e₁ e₁)
  have h:u≠0:=fun k=>a.ne' (congrArg Prod.snd k)
  have q₁:G u e₁=0:=by
    rw [nativeLinearAngularRead G u]
    change -G e₂ e₁*G e₁ e₁+G e₁ e₁*G e₂ e₁=0
    ring
  have q₂:G u e₂=0:=by
    rw [nativeLinearAngularRead G u]
    change -G e₂ e₁*G e₁ e₂+G e₁ e₁*G e₂ e₂=0
    unfold nativeAngularMatrixDet at z
    linear_combination z
  have eq:=nativeLinearAngularRead (G u) u
  rw [q₁,q₂] at eq
  exact (positive u h).ne' (by simpa using eq)

def nativeAngularKoszulCovector (G:Y→B)(x u v w:Y):ℝ:=
  (fderiv ℝ G x u v w+fderiv ℝ G x v u w-fderiv ℝ G x w u v)/2

def nativeActualAngularConnection (G:Y→B)(x u v:Y):Y:=
  let k₁:=nativeAngularKoszulCovector G x u v e₁
  let k₂:=nativeAngularKoszulCovector G x u v e₂
  ((G x e₂ e₂*k₁-G x e₂ e₁*k₂)/nativeAngularMatrixDet (G x),
   (G x e₁ e₁*k₂-G x e₁ e₂*k₁)/nativeAngularMatrixDet (G x))

theorem native_angular_koszul_price_is_read_on_the_same_two_genuine_coordinate_axes
    (G:Y→B)(x:Y)(nd:nativeAngularMatrixDet (G x)≠0)(u v w:Y):
    G x (nativeActualAngularConnection G x u v) w=nativeAngularKoszulCovector G x u v w:=by
  let C:=nativeActualAngularConnection G x u v
  let k:=nativeAngularKoszulCovector G x u v
  have ec(i:Y):G x C i=C.1*G x e₁ i+C.2*G x e₂ i:=by
    simpa [smul_eq_mul] using congrArg (fun L:Y→L[ℝ]ℝ=>L i) (nativeLinearAngularRead (G x) C)
  have first:G x C e₁=k e₁:=by
    rw [ec]
    dsimp only [C,nativeActualAngularConnection,Prod.fst,Prod.snd,k]
    field_simp [nd];unfold nativeAngularMatrixDet;ring
  have second:G x C e₂=k e₂:=by
    rw [ec]
    dsimp only [C,nativeActualAngularConnection,Prod.fst,Prod.snd,k]
    field_simp [nd];unfold nativeAngularMatrixDet;ring
  have cov:k w=w.1*k e₁+w.2*k e₂:=by
    conv_lhs=>rw [nativeAngularAxisRead w]
    simp only [k,nativeAngularKoszulCovector,map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul];ring
  change G x C w=k w
  rw [nativeLinearAngularRead (G x C) w,first,second,cov] <;> rfl

/-- The actual coefficient depends smoothly on its three arguments near
every genuine point. The denominator here is the determinant of the SAME
physical angular Gram, rather than an arbitrary background Euclidean one. -/
theorem the_actual_angular_connection_of_a_smooth_nondegenerate_original_chart_is_jointly_smooth
    (G:Y→B)(x u v:Y)(gs:ContDiffAt ℝ ∞ G x)(nd:nativeAngularMatrixDet (G x)≠0):
    ContDiffAt ℝ ∞ (fun p:Y×Y×Y=>nativeActualAngularConnection G p.1 p.2.1 p.2.2) (x,u,v):=by
  have D:=gs.fderiv_right (m:=∞) (by simp)
  unfold nativeActualAngularConnection nativeAngularKoszulCovector nativeAngularMatrixDet at *
  fun_prop (disch:=assumption)

/-- Directly differentiate the scalar two-slot pullback identity on the
actual open coordinate germ. -/
theorem the_derivative_of_the_actual_two_slot_angular_isometry_is_the_koszul_three_slot_identity
    (G:Y→B)(F:Y→Y)(x:Y)(gx:DifferentiableAt ℝ G x)(gy:DifferentiableAt ℝ G (F x))
    (fs:ContDiffAt ℝ ∞ F x)
    (eq:∀ᶠ y in 𝓝 x,∀v w,G (F y) (fderiv ℝ F y v) (fderiv ℝ F y w)=G y v w)
    (a b c:Y):
    let L:=fderiv ℝ F x;let J:=fderiv ℝ (fderiv ℝ F) x
    fderiv ℝ G x a b c=fderiv ℝ G (F x) (L a) (L b) (L c)+
      G (F x) (J a b) (L c)+G (F x) (L b) (J a c):=by
  intro L J
  let r:=fun t:ℝ=>x+t • a
  have zr:r 0=x:=by simp [r]
  have dr:HasDerivAt r a 0:=by simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add x
  have df:HasDerivAt (F∘r) (L a) 0:=(fs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 dr zr.symm
  have cols(w:Y):HasDerivAt (fun t=>fderiv ℝ F (r t) w) (J a w) 0:=by
    have dL:=(fs.fderiv_right (m:=1) (by simp)).differentiableAt (by decide)
    simpa using (dL.hasFDerivAt.comp_hasDerivAt_of_eq 0 dr zr.symm).clm_apply (hasDerivAt_const (0:ℝ) w)
  have hit : F x = (F ∘ r) 0 := (congrArg F zr).symm
  have gout : HasFDerivAt G (fderiv ℝ G (F x)) (F x) := gy.hasFDerivAt
  have gcurve := HasFDerivAt.comp_hasDerivAt_of_eq (l := G) (l' := fderiv ℝ G (F x))
    (f := F ∘ r) (f' := L a) (0 : ℝ) gout df hit
  have target := gcurve.clm_apply (cols b)
  have RHS:=target.clm_apply (cols c)
  have gin : HasFDerivAt G (fderiv ℝ G x) x := gx.hasFDerivAt
  have gbase : HasDerivAt (G∘r) (fderiv ℝ G x a) (0:ℝ) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (l:=G) (l':=fderiv ℝ G x)
      (f:=r) (f':=a) (0:ℝ) gin dr zr.symm
  have gb : HasDerivAt (fun t:ℝ => G (r t) b) (fderiv ℝ G x a b) (0:ℝ) := by
    simpa only [Function.comp_apply,map_zero,zero_add,add_zero] using
      gbase.clm_apply (hasDerivAt_const (0:ℝ) b)
  have LHS : HasDerivAt (fun t:ℝ => G (r t) b c) (fderiv ℝ G x a b c) (0:ℝ) := by
    simpa only [map_zero,zero_add,add_zero] using gb.clm_apply (hasDerivAt_const (0:ℝ) c)
  have rl:Tendsto r (𝓝 0) (𝓝 x):=by simpa only [zr] using dr.continuousAt.tendsto
  have e: (fun t:ℝ=>G (r t) b c)=ᶠ[𝓝 0]fun t=>G (F (r t)) (fderiv ℝ F (r t) b) (fderiv ℝ F (r t) c):=
    (rl.eventually eq).mono fun t h=>(h b c).symm
  have h:= (LHS.congr_of_eventuallyEq e.symm).unique RHS
  simpa [Function.comp_apply,zr,L,J,add_assoc,add_comm,add_left_comm] using h

/-- The connection identity, in the physical angular chart itself, for
every two genuine tangent directions. Its proof uses only metric pullback,
the original positive Gram, and symmetry of the second derivative. -/
theorem an_actual_smooth_local_angular_isometry_intertwines_the_connection_of_that_same_positive_metric
    (G:Y→B)(F:Y→Y)(x:Y)(gx:ContDiffAt ℝ ∞ G x)(gy:ContDiffAt ℝ ∞ G (F x))
    (fs:ContDiffAt ℝ ∞ F x)(sur:Surjective (fderiv ℝ F x))
    (pos:∀w:Y,w≠0→0<G x w w)(pos':∀w:Y,w≠0→0<G (F x) w w)
    (sym:∀v w,G (F x) v w=G (F x) w v)
    (eq:∀ᶠ y in 𝓝 x,∀v w,G (F y) (fderiv ℝ F y v) (fderiv ℝ F y w)=G y v w)(a b:Y):
    let L:=fderiv ℝ F x;let J:=fderiv ℝ (fderiv ℝ F) x
    J a b =L (nativeActualAngularConnection G x a b)-nativeActualAngularConnection G (F x) (L a) (L b):=by
  intro L J
  let k:=nativeActualAngularConnection G x a b
  let h:=nativeActualAngularConnection G (F x) (L a) (L b)
  have nd:=the_genuine_positive_angular_gram_has_nonzero_native_matrix_determinant (G x) pos
  have nd':=the_genuine_positive_angular_gram_has_nonzero_native_matrix_determinant (G (F x)) pos'
  have d:=the_derivative_of_the_actual_two_slot_angular_isometry_is_the_koszul_three_slot_identity G F x (gx.differentiableAt (by simp)) (gy.differentiableAt (by simp)) fs eq
  have jSym:=fs.isSymmSndFDerivAt (by simp)
  have all(w:Y):G (F x) (J a b-(L k-h)) w=0:=by
    obtain ⟨c,rc⟩:=sur w
    rw [←rc]
    change G (F x) (J a b-(L k-h)) (L c)=0
    simp only [map_sub,ContinuousLinearMap.sub_apply]
    rw [eq.self_of_nhds k c]
    change G (F x) (J a b) (L c) - (G x (nativeActualAngularConnection G x a b) c -
      G (F x) (nativeActualAngularConnection G (F x) (L a) (L b)) (L c))=0
    rw [native_angular_koszul_price_is_read_on_the_same_two_genuine_coordinate_axes _ _ nd,
      native_angular_koszul_price_is_read_on_the_same_two_genuine_coordinate_axes _ _ nd']
    unfold nativeAngularKoszulCovector
    rw [d a b c,d b a c,d c a b]
    have js₁:J b a=J a b:=jSym b a
    have js₂:J c a=J a c:=jSym c a
    have js₃:J c b=J b c:=jSym c b
    rw [js₁,js₂,js₃,sym (J a c) (L b)]
    ring
  change J a b=L k-h
  apply sub_eq_zero.mp
  by_contra n
  exact (pos' _ n).ne' (all _)
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.an_actual_smooth_local_angular_isometry_intertwines_the_connection_of_that_same_positive_metric