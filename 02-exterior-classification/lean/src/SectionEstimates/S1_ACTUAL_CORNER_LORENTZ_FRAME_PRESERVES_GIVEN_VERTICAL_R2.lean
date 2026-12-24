
import TOD2_REALIZATION_ACTUAL_INTERPOLATED_NATIVE_OBSERVERS_SAME_FUTURE_R2

/-! An exact dual clock line and a positive true clock kernel give the
required bona fide continuous-linear Lorentz frame at one actual
point. No global frame or polar coordinates are required. -/
namespace EMClassification.ConverseGlue
open Set Function Module
open scoped BigOperators
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel

theorem actualS1_clock_dual_negative_line_frame_keeps_vertical
    (B:E→L[ℝ]E→L[ℝ]ℝ) (l:E→L[ℝ]ℝ) (V:E) (κ:ℝ)
    (κ0:0<κ) (L:l V=1) (S:∀u v,B u v=B v u)
    (dual:∀u,B u V= -κ*l u)
    (pos:∀u,l u=0→u≠0→0<B u u) :
    ∃ A:E≃L[ℝ]E,(A V 0=Real.sqrt κ ∧ ∀ i:Ix3,A V i.succ=0) ∧ ∀ u v,B u v= -(A u 0*A v 0)+∑ i:Ix3,A u i.succ*A v i.succ := by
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
  have YV : Y V=0 := by
    apply Subtype.ext
    rw [Q,L,one_smul,sub_self,Submodule.coe_zero]
  have keep : Ab V 0=Real.sqrt κ ∧ ∀ i:Ix3,Ab V i.succ=0 := by
    constructor
    · change A V 0=Real.sqrt κ
      rw [az,L,mul_one]
    · intro i
      change A V i.succ=0
      rw [asu,YV,map_zero,Finsupp.zero_apply,mul_zero]
  refine ⟨Ab,keep,fun u v=>?_⟩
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

/-- The normal form at a real physical corner preserves the given
future timelike vertical. In the original time/base affine chart,
the spatial hyperplane is merely sheared by adding multiples of
that same vertical; a different vertical foliation is not chosen. -/
theorem actualS1_corner_lorentz_normal_form_keeps_given_written_vertical
    (B:E→L[ℝ]E→L[ℝ]ℝ) (A₀:E≃L[ℝ]E)
    (read:∀ u v,B u v= -(A₀ u 0*A₀ v 0)+∑ i:Ix3,A₀ u i.succ*A₀ v i.succ)
    (v:E) (V:B v v<0) :
    ∃ A:E≃L[ℝ]E,(0<A v 0 ∧ ∀ i:Ix3,A v i.succ=0) ∧
      ∀ u w,B u w= -(A u 0*A w 0)+∑ i:Ix3,A u i.succ*A w i.succ := by
  let κ := -B v v
  have κ0 : 0<κ := neg_pos.mpr V
  let m : E→L[ℝ]ℝ := (-κ⁻¹) • B.flip v
  have mv (u:E) : m u= -κ⁻¹*B u v := rfl
  have vB : B v v= -κ := by simp [κ]
  have M : m v=1 := by rw [mv,vB]; field_simp [κ0.ne']
  have Du (u:E) : B u v= -κ*m u := by rw [mv]; field_simp [κ0.ne']
  have S (u w:E) : B u w=B w u := by rw [read,read]; simp only [mul_comm]
  obtain ⟨l,L,LP⟩ := actual_same_lorentz_form_positive_clock_from_negative_native_observer B A₀ read v V
  have K (w:E) (mw:m w=0) (w0:w≠0) : 0<B w w := by
    let c := l w/l v
    let z := w-c • v
    have Cz : l z=0 := by
      have e : c*l v=l w := div_mul_cancel₀ _ L.ne'
      rw [show z=w-c • v from rfl,map_sub,map_smul,smul_eq_mul,e,sub_self]
    have q : B w v=0 := by rw [Du,mw,mul_zero]
    have z0 : z≠0 := by
      intro h
      have H := congrArg m h
      rw [show z=w-c • v from rfl,map_sub,map_smul,mw,M,smul_eq_mul,mul_one,map_zero,zero_sub,neg_eq_zero] at H
      apply w0
      simpa only [z,H,zero_smul,sub_zero] using h
    have P := LP z Cz z0
    have Expand : B z z=B w w+c^2*B v v := by
      simp only [z,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,S v w,q,mul_zero,sub_zero]
      ring
    rw [Expand] at P
    exact P.trans_le (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) V.le))
  obtain ⟨A,⟨A0,As⟩,AA⟩ :=
    actualS1_clock_dual_negative_line_frame_keeps_vertical B m v κ κ0 M S Du K
  exact ⟨A,⟨A0.symm ▸ Real.sqrt_pos.mpr κ0,As⟩,AA⟩

end
end EMClassification.ConverseGlue
#print axioms EMClassification.ConverseGlue.actualS1_clock_dual_negative_line_frame_keeps_vertical
#print axioms EMClassification.ConverseGlue.actualS1_corner_lorentz_normal_form_keeps_given_written_vertical
