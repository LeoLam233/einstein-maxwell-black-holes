
import TOD2_REALIZATION_ACTUAL_CLOCK_KERNEL_ORTHOGONAL_BASIS_R4

/-! An exact dual clock line and a positive true clock kernel give the
required bona fide continuous-linear Lorentz frame at one actual
point. No global frame or polar coordinates are required. -/
namespace EMClassification.ConverseGlue
open Set Function Module
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem actual_clock_dual_negative_line_and_positive_kernel_produce_Lorentz_CLE
    (B:E→L[ℝ]E→L[ℝ]ℝ) (l:E→L[ℝ]ℝ) (V:E) (κ:ℝ)
    (κ0:0<κ) (L:l V=1) (S:∀u v,B u v=B v u)
    (dual:∀u,B u V= -κ*l u)
    (pos:∀u,l u=0→u≠0→0<B u u) :
    ∃ A:E≃L[ℝ]E,∀ u v,B u v= -(A u 0*A v 0)+∑ i:Ix3,A u i.succ*A v i.succ := by
  let ker:=l.toLinearMap.ker
  obtain ⟨b,bpos,borth⟩:=actual_clock_kernel_has_true_spatial_orthogonal_basis B l V L S pos
  let Y:E→ₗ[ℝ]ker :=
    { toFun:=fun u=>⟨u-l u • V,by change l (u-l u • V)=0;rw [map_sub,map_smul,L,smul_eq_mul,mul_one,sub_self]⟩
      map_add':=by
        intro u v
        apply Subtype.ext
        change u+v-l (u+v) • V=(u-l u • V)+(v-l v • V)
        rw [map_add,add_smul]
        abel
      map_smul':=by
        intro a u
        apply Subtype.ext
        change a • u-l (a • u) • V=a • (u-l u • V)
        rw [map_smul,smul_eq_mul,smul_sub,smul_smul] }
  let β:=fun i:Ix3=>B (b i).val (b i).val
  let row0 := Real.sqrt κ • l.toLinearMap
  let rowS:=fun i:Ix3=>Real.sqrt (β i) • ((b.coord i).comp Y)
  let A₀:E→ₗ[ℝ](Ix4→ℝ) := LinearMap.pi (Fin.cases row0 rowS)
  let A:E→ₗ[ℝ]E :=
    {toFun:=fun x=>WithLp.toLp 2 (A₀ x)
     map_add':=by
       intro x y
       apply PiLp.ext
       exact fun i=>congrFun (map_add A₀ x y) i
     map_smul':=by
       intro a x
       apply PiLp.ext
       exact fun i=>congrFun (map_smul A₀ a x) i}
  have az (x:E) : A x 0=Real.sqrt κ*l x := rfl
  have asu (x:E) (i:Ix3) : A x i.succ=Real.sqrt (β i)*b.repr (Y x) i := rfl
  have Q (x:E) : (Y x).val=x-l x • V := rfl
  have sp (x:E) : l ((Y x).val)=0 := (Y x).property
  have full (u:E) : u=l u • V+(Y u).val := by rw [Q]; abel
  have kinj (u:E) (U:A u=0) : u=0 := by
    have L0 : l u=0 := by
      have Z := congrArg (fun x:E=>x 0) U
      change A u 0=0 at Z
      rw [az] at Z
      exact (mul_eq_zero.mp Z).resolve_left (Real.sqrt_pos.2 κ0).ne'
    have K0 (i:Ix3) : b.repr (Y u) i=0 := by
      have Z := congrArg (fun x:E=>x i.succ) U
      change A u i.succ=0 at Z
      rw [asu] at Z
      exact (mul_eq_zero.mp Z).resolve_left (Real.sqrt_pos.2 (bpos i)).ne'
    have yz : Y u=0 := b.repr.injective (Finsupp.ext (fun i=>by simpa only [map_zero,Finsupp.zero_apply] using K0 i))
    rw [full u,L0,yz,zero_smul,Submodule.coe_zero,zero_add]
  have inj : Injective A := by
    intro u v H
    apply sub_eq_zero.mp
    apply kinj
    rw [map_sub,H,sub_self]
  have surge : Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=A) rfl).mp inj
  let Ab : E≃L[ℝ]E := (LinearEquiv.ofBijective A ⟨inj,surge⟩).toContinuousLinearEquiv
  have bval (u v:ker) : B u.val v.val=∑ i:Ix3,β i*b.repr u i*b.repr v i := by
    have W (x:ker) : x.val=∑ i:Ix3,b.repr x i • (b i).val := by
      have H : ker.subtype (∑i:Ix3,b.repr x i • b i)=x.val :=
        congrArg (fun y:ker=>ker.subtype y) (b.sum_repr x)
      rw [map_sum] at H
      refine H.symm.trans (Finset.sum_congr rfl ?_)
      intro i _
      exact ker.subtype.map_smul (b.repr x i) (b i)
    have r (i:Ix3) : B (b i).val v.val=b.repr v i*β i := by
      rw [W v,map_sum]
      simp only [map_smul,smul_eq_mul]
      exact Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ J=>by
        rw [borth i j (Ne.symm J),mul_zero])
    conv_lhs => rw [W u]
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [r]
    ring
  have Vv : B V V= -κ := by rw [dual V,L,mul_one]
  have diag (u v:E) : B u v= -κ*l u*l v+B (Y u).val (Y v).val := by
    have z (x:E) : B (Y x).val V=0 := by rw [dual,sp,mul_zero]
    have z' (x:E) : B V (Y x).val=0 := (S _ _).trans (z x)
    calc
      _=B (l u • V+(Y u).val) (l v • V+(Y v).val) := congrArg₂ (fun u v=>B u v) (full u) (full v)
      _=_ := by
        simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,z,z',Vv,mul_zero,add_zero,zero_add]
        ring
  refine ⟨Ab,fun u v=>?_⟩
  change B u v= -(A u 0*A v 0)+∑ i:Ix3,A u i.succ*A v i.succ
  rw [diag,bval,az,az]
  have H (i:Ix3) : A u i.succ*A v i.succ=β i*b.repr (Y u) i*b.repr (Y v) i := by
    rw [asu,asu]
    calc
      _=(Real.sqrt (β i))^2*b.repr (Y u) i*b.repr (Y v) i := by ring
      _=_ := by rw [Real.sq_sqrt (bpos i).le]
  simp only [H]
  have T : Real.sqrt κ * Real.sqrt κ=κ := Real.mul_self_sqrt κ0.le
  calc
    _=-(Real.sqrt κ*Real.sqrt κ*l u*l v)+∑i:Ix3,β i*b.repr (Y u) i*b.repr (Y v) i := by rw [T];ring
    _=_ := by ring

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actual_clock_dual_negative_line_and_positive_kernel_produce_Lorentz_CLE
