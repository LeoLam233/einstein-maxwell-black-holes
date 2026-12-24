import TOD2_NORM_ORIGINAL_FIXED_TRANSVERSE_MIXED_SOURCE

/-! Differentiate the original planar twist relation in the
true transverse direction. Exact symmetry of the actual
second derivative makes the main term C∇G, and every other
term is retained before any weak bound is applied. -/
namespace EMClassification
open Set Filter Function
open scoped BigOperators ContDiff Topology
noncomputable section
set_option maxRecDepth 4100
set_option maxHeartbeats 2450000
local notation "E" => NormTransverseCylinder

def normTransverseActualDirectional (x u : E) (f : E→ℝ) : ℝ := fderiv ℝ f x u

theorem norm_transverse_direction_mul (x u : E) (f g : E→ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    normTransverseActualDirectional x u (fun y=>f y*g y)=
      normTransverseActualDirectional x u f*g x+f x*normTransverseActualDirectional x u g := by
  have q := congrArg (fun P:E→L[ℝ]ℝ=>P u) (fderiv_fun_mul hf hg)
  unfold normTransverseActualDirectional
  simp only [add_apply,smul_apply,smul_eq_mul] at q
  exact q.trans (by ring)

theorem norm_transverse_actual_commute_vertical_horizontal
    (f : E→ℝ) (x : E) (h : ContDiffAt ℝ 2 f x) (k : Fin 2) :
    let w := normTransverseVerticalDirection
    let u := normTransverseHorizDirection k
    normTransverseActualDirectional x w (fun y=>normTransverseActualDirectional y u f)=
      normTransverseActualDirectional x u (fun y=>normTransverseActualDirectional y w f) := by
  intro w u
  let d := fderiv ℝ f
  have D := (h.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have q (p q : E) :
      normTransverseActualDirectional x p (fun y=>normTransverseActualDirectional y q f)=fderiv ℝ d x p q := by
    have c := (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp x D.hasFDerivAt
    exact congrArg (fun P:E→L[ℝ]ℝ=>P p) c.fderiv
  rw [q w u,q u w]
  exact h.isSymmSndFDerivAt (by simp) w u

theorem norm_actual_transverse_D_gradient_exact
    (f D : E→ℝ) (A ℓ Ω : E→Fin 2→ℝ) (C : E→Fin 2→Fin 2→ℝ)
    (x : E) (hf : ContDiffAt ℝ 2 f x)
    (hD : DifferentiableAt ℝ D x)
    (hA : ∀i,DifferentiableAt ℝ (fun y=>A y i) x)
    (hℓ : ∀i,DifferentiableAt ℝ (fun y=>ℓ y i) x)
    (hC : ∀i j,DifferentiableAt ℝ (fun y=>C y i j) x)
    (source : Fin 2→ℝ)
    (curl :
      ∀i,normTransverseActualDirectional x normTransverseVerticalDirection (fun y=>Ω y i)-
          normTransverseActualDirectional x (normTransverseHorizDirection i) D=source i)
    (phys :
      let W := fun y=>normTransverseActualDirectional y normTransverseVerticalDirection f
      let U := fun y j=>normTransverseActualDirectional y (normTransverseHorizDirection j) f
      ∀i,(fun y=>Ω y i)=ᶠ[𝓝 x]
        (fun y=>A y i*D y+∑j,C y i j*(U y j-A y j*W y)+f y*ℓ y i)) :
    let w := normTransverseVerticalDirection
    let G := fun y=>normTransverseActualDirectional y w f
    let U := fun y j=>normTransverseActualDirectional y (normTransverseHorizDirection j) f
    let d := normTransverseActualDirectional x w
    ∀i,
    normTransverseActualDirectional x (normTransverseHorizDirection i) D=
      (∑j,C x i j*normTransverseActualDirectional x (normTransverseHorizDirection j) G)+
      (d (fun y=>A y i)*D x+A x i*d D+
      ∑j,d (fun y=>C y i j)*(U x j-A x j*G x)-
        ∑j,C x i j*(d (fun y=>A y j)*G x+A x j*d G)+
      G x*ℓ x i+f x*d (fun y=>ℓ y i)-source i) := by
  classical
  intro w G U d i
  have fwd := (hf.fderiv_right (m:=1) (by decide)).differentiableAt (by decide)
  have reg (u:E) : DifferentiableAt ℝ (fun y=>normTransverseActualDirectional y u f) x :=
    (ContinuousLinearMap.apply ℝ ℝ u).differentiableAt.comp x fwd
  have hG : DifferentiableAt ℝ G x := reg w
  have hU (j : Fin 2) : DifferentiableAt ℝ (fun y=>U y j) x := reg (normTransverseHorizDirection j)
  have hf₀ := hf.differentiableAt (by decide)
  let M := fun j:Fin 2=>fun y:E=>U y j-A y j*G y
  let term := fun j:Fin 2=>fun y:E=>C y i j*M j y
  have hM (j : Fin 2) : DifferentiableAt ℝ (M j) x := (hU j).sub ((hA j).mul hG)
  have ht (j : Fin 2) (_ : j∈Finset.univ) : DifferentiableAt ℝ (term j) x :=
    (hC i j).mul (hM j)
  have hsum : DifferentiableAt ℝ (fun y=>∑j,term j y) x := DifferentiableAt.fun_sum ht
  have HA := congrArg (fun P:E→L[ℝ]ℝ=>P w) (fderiv_fun_add ((hA i).mul hD) hsum)
  have HB := congrArg (fun P:E→L[ℝ]ℝ=>P w)
    (fderiv_fun_add (((hA i).mul hD).add hsum) (hf₀.mul (hℓ i)))
  have HS := congrArg (fun P:E→L[ℝ]ℝ=>P w) (fderiv_fun_sum ht)
  simp only [add_apply,sum_apply] at HA HB HS
  have dM (j : Fin 2) : d (M j)=
      normTransverseActualDirectional x (normTransverseHorizDirection j) G-
        (d (fun y=>A y j)*G x+A x j*d G) := by
    have law := congrArg (fun P:E→L[ℝ]ℝ=>P w) (fderiv_fun_sub (hU j) ((hA j).mul hG))
    simp only [sub_apply] at law
    change d (M j)=d (fun y=>U y j)-d (fun y=>A y j*G y) at law
    have product := norm_transverse_direction_mul x w _ _ (hA j) hG
    change d (fun y=>A y j*G y)=d (fun y=>A y j)*G x+A x j*d G at product
    have swap := norm_transverse_actual_commute_vertical_horizontal f x hf j
    change d (fun y=>U y j)=normTransverseActualDirectional x (normTransverseHorizDirection j) G at swap
    rw [law,product,swap]
  have de : d (fun z=>Ω z i)=d (fun z=>A z i*D z+(∑j,term j z)+f z*ℓ z i) :=
    congrArg (fun P:E→L[ℝ]ℝ=>P w) (phys i).fderiv_eq
  have S₀ : d (fun z=>(A z i*D z+(∑j,term j z))+f z*ℓ z i)=
      d (fun z=>A z i*D z)+(∑j,d (term j))+d (fun z=>f z*ℓ z i) := by
    change d (fun z=>(A z i*D z+(∑j,term j z))+f z*ℓ z i)=
      d (fun z=>A z i*D z+(∑j,term j z))+d (fun z=>f z*ℓ z i) at HB
    change d (fun z=>A z i*D z+(∑j,term j z))=
      d (fun z=>A z i*D z)+d (fun z=>∑j,term j z) at HA
    change d (fun z=>∑j,term j z)=(∑j,d (term j)) at HS
    rw [HB,HA,HS]
  have M₁ (j : Fin 2) : d (term j)=
      d (fun z=>C z i j)*(U x j-A x j*G x)+
      C x i j*(normTransverseActualDirectional x (normTransverseHorizDirection j) G-
        (d (fun z=>A z j)*G x+A x j*d G)) := by
    have P₁ := norm_transverse_direction_mul x w _ _ (hC i j) (hM j)
    change d (term j)=d (fun y=>C y i j)*M j x+C x i j*d (M j) at P₁
    rw [P₁,dM j]
  have P := curl i
  change d (fun y=>Ω y i)-normTransverseActualDirectional x (normTransverseHorizDirection i) D=source i at P
  have aD := norm_transverse_direction_mul x w _ _ (hA i) hD
  have fL := norm_transverse_direction_mul x w _ _ hf₀ (hℓ i)
  change d (fun y=>A y i*D y)=d (fun y=>A y i)*D x+A x i*d D at aD
  change d (fun y=>f y*ℓ y i)=G x*ℓ x i+f x*d (fun y=>ℓ y i) at fL
  rw [de,S₀,aD,fL] at P
  simp_rw [M₁,Fin.sum_univ_two,mul_sub] at P
  simp only [Fin.sum_univ_two,mul_sub]
  linarith only [P]

end
end EMClassification
#print axioms EMClassification.norm_transverse_actual_commute_vertical_horizontal
#print axioms EMClassification.norm_actual_transverse_D_gradient_exact

