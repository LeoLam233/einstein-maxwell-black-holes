import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import C30RSeatSpin.OriginalPhysicalTheSameCompactSimplyConnectedAngularCarrierCannotHaveItsOwnFlatLocalAffineChartsR4

/-! On a local overlap of two Euclidean readings of the same physical
angular metric, the true derivative columns are orthonormal. Symmetry of
the actual second derivative forces the two columns to be locally
constant. This proves all affine-overlap data used by the developing map;
no discrete transition or holonomy data are prescribed. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Filter Topology Metric Function
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "E" => OriginalFlatAngularPlane

def physicalFlatAngularDot (u v : E) : ℝ := u.1*v.1+u.2*v.2
def physicalFlatAngularAxis0 : E := (1,0)
def physicalFlatAngularAxis1 : E := (0,1)

local notation "◇" => physicalFlatAngularDot
local notation "e₀" => physicalFlatAngularAxis0
local notation "e₁" => physicalFlatAngularAxis1

private theorem physical_flat_angular_basis (w : E) : w=w.1•e₀+w.2•e₁ := by
  apply Prod.ext <;> simp [physicalFlatAngularAxis0,physicalFlatAngularAxis1]

private theorem physical_flat_angular_linear_on_basis
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (L : E→L[ℝ]V) (w : E) :
    L w=w.1•L e₀+w.2•L e₁ := by
  calc
    _=L (w.1•e₀+w.2•e₁) := congrArg L (physical_flat_angular_basis w)
    _=_ := by rw [map_add,map_smul,map_smul]

private theorem physical_flat_angular_dot_comm (u v : E) : ◇ u v=◇ v u := by
  unfold physicalFlatAngularDot
  ring

private theorem physical_flat_angular_det_nonzero {u v : E}
    (uu : ◇ u u=1) (vv : ◇ v v=1) (uv : ◇ u v=0) : u.1*v.2-u.2*v.1≠0 := by
  have d : (u.1*v.2-u.2*v.1)^2=1 := calc
    _=◇ u u*◇ v v-(◇ u v)^2 := by unfold physicalFlatAngularDot; ring
    _=_ := by rw [uu,vv,uv]; norm_num
  intro z
  rw [z] at d
  norm_num at d

private theorem physical_flat_angular_test_with_its_two_real_columns {u v : E}
    (D : u.1*v.2-u.2*v.1≠0) {w : E} (wu : ◇ w u=0) (wv : ◇ w v=0) : w=0 := by
  have h₁ : (u.1*v.2-u.2*v.1)*w.1=0 := by
    unfold physicalFlatAngularDot at wu wv
    linear_combination v.2*wu-u.2*wv
  have h₂ : (u.1*v.2-u.2*v.1)*w.2=0 := by
    unfold physicalFlatAngularDot at wu wv
    linear_combination u.1*wv-v.1*wu
  exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left D) ((mul_eq_zero.mp h₂).resolve_left D)

private theorem physical_flat_angular_dot_derivative {f g : E→E} (x v : E)
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y=>◇ (f y) (g y)) x v =
      ◇ (fderiv ℝ f x v) (g x)+◇ (f x) (fderiv ℝ g x v) := by
  have U₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x df.hasFDerivAt
  have U₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x df.hasFDerivAt
  have V₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp x dg.hasFDerivAt
  have V₂ := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp x dg.hasFDerivAt
  have D := ((U₁.mul V₁).add (U₂.mul V₂)).fderiv
  change fderiv ℝ (fun y=>(f y).1*(g y).1+(f y).2*(g y).2) x=_ at D
  unfold physicalFlatAngularDot
  rw [D]
  simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,Function.comp_apply]
  change (f x).1*((fderiv ℝ g x v).1)+(g x).1*((fderiv ℝ f x v).1)+
    ((f x).2*((fderiv ℝ g x v).2)+(g x).2*((fderiv ℝ f x v).2))=_
  ring

private theorem the_physical_orthogonal_chart_change_has_no_second_derivative
    {O : Set E} (op : IsOpen O) {f : E→E} (smooth : ContDiffOn ℝ 2 f O)
    (physical : ∀ y∈O,
      ◇ (fderiv ℝ f y e₀) (fderiv ℝ f y e₀)=1 ∧
      ◇ (fderiv ℝ f y e₁) (fderiv ℝ f y e₁)=1 ∧
      ◇ (fderiv ℝ f y e₀) (fderiv ℝ f y e₁)=0)
    (x : E) (hx : x∈O) : fderiv ℝ (fderiv ℝ f) x=0 := by
  let U (y : E) := fderiv ℝ f y e₀
  let V (y : E) := fderiv ℝ f y e₁
  have hAt := (smooth x hx).contDiffAt (op.mem_nhds hx)
  have ds : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hAt.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have read (a : E) :
      fderiv ℝ (fun y=>fderiv ℝ f y a) x=(ContinuousLinearMap.apply ℝ E a).comp (fderiv ℝ (fderiv ℝ f) x) :=
    ((ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x ds.hasFDerivAt).fderiv
  have dU : DifferentiableAt ℝ U x := ds.clm_apply (differentiableAt_const e₀)
  have dV : DifferentiableAt ℝ V x := ds.clm_apply (differentiableAt_const e₁)
  have killU (w : E) : ◇ (fderiv ℝ U x w) (U x)=0 := by
    have g : (fun y=>◇ (U y) (U y)) =ᶠ[𝓝 x] fun _=>1 := by
      filter_upwards [op.mem_nhds hx] with y hy using (physical y hy).1
    have E₀ := physical_flat_angular_dot_derivative x w dU dU
    rw [g.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv,ContinuousLinearMap.zero_apply,physical_flat_angular_dot_comm (U x)] at E₀
    linarith only [E₀]
  have killV (w : E) : ◇ (fderiv ℝ V x w) (V x)=0 := by
    have g : (fun y=>◇ (V y) (V y)) =ᶠ[𝓝 x] fun _=>1 := by
      filter_upwards [op.mem_nhds hx] with y hy using (physical y hy).2.1
    have E₀ := physical_flat_angular_dot_derivative x w dV dV
    rw [g.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (1:ℝ) x).fderiv,ContinuousLinearMap.zero_apply,physical_flat_angular_dot_comm (V x)] at E₀
    linarith only [E₀]
  have killMix (w : E) : ◇ (fderiv ℝ U x w) (V x)+◇ (U x) (fderiv ℝ V x w)=0 := by
    have g : (fun y=>◇ (U y) (V y)) =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [op.mem_nhds hx] with y hy using (physical y hy).2.2
    have E₀ := physical_flat_angular_dot_derivative x w dU dV
    rw [g.fderiv_eq,(hasFDerivAt_const (𝕜:=ℝ) (0:ℝ) x).fderiv,ContinuousLinearMap.zero_apply] at E₀
    exact E₀.symm
  have calcU (w : E) : fderiv ℝ U x w=fderiv ℝ (fderiv ℝ f) x w e₀ := by
    unfold U
    rw [read]
    rfl
  have calcV (w : E) : fderiv ℝ V x w=fderiv ℝ (fderiv ℝ f) x w e₁ := by
    unfold V
    rw [read]
    rfl
  have swap : fderiv ℝ U x e₁=fderiv ℝ V x e₀ := by
    rw [calcU,calcV]
    exact (hAt.isSymmSndFDerivAt (by simp)).eq e₁ e₀
  obtain ⟨a,b,c⟩ := physical x hx
  have det : (U x).1*(V x).2-(U x).2*(V x).1≠0 := physical_flat_angular_det_nonzero a b c
  have uv : fderiv ℝ U x e₁=0 :=
    physical_flat_angular_test_with_its_two_real_columns det (killU e₁) (by rw [swap]; exact killV e₀)
  have vu : fderiv ℝ V x e₀=0 := swap.symm.trans uv
  have uu : fderiv ℝ U x e₀=0 := by
    have p := killMix e₀
    rw [vu] at p
    have q : ◇ (U x) 0=0 := by simp [physicalFlatAngularDot]
    rw [q,add_zero] at p
    exact physical_flat_angular_test_with_its_two_real_columns det (killU e₀) p
  have vv : fderiv ℝ V x e₁=0 := by
    have p := killMix e₁
    rw [uv] at p
    have q : ◇ 0 (V x)=0 := by simp [physicalFlatAngularDot]
    rw [q,zero_add,physical_flat_angular_dot_comm] at p
    exact physical_flat_angular_test_with_its_two_real_columns det p (killV e₁)
  have colU : fderiv ℝ U x=0 := by
    apply ContinuousLinearMap.ext
    intro z
    rw [physical_flat_angular_linear_on_basis,uu,uv]
    simp
  have colV : fderiv ℝ V x=0 := by
    apply ContinuousLinearMap.ext
    intro z
    rw [physical_flat_angular_linear_on_basis,vu,vv]
    simp
  apply ContinuousLinearMap.ext
  intro y
  apply ContinuousLinearMap.ext
  intro z
  have a₀ : fderiv ℝ (fderiv ℝ f) x y e₀=0 := by rw [←calcU,colU]; rfl
  have a₁ : fderiv ℝ (fderiv ℝ f) x y e₁=0 := by rw [←calcV,colV]; rfl
  rw [physical_flat_angular_linear_on_basis,a₀,a₁]
  simp

theorem the_same_genuine_two_dimensional_euclidean_overlap_is_one_affine_homeomorphism_as_a_local_germ
    {O : Set E} (op : IsOpen O) {f : E→E} (smooth : ContDiffOn ℝ 2 f O)
    (physical : ∀ y∈O,
      ◇ (fderiv ℝ f y e₀) (fderiv ℝ f y e₀)=1 ∧
      ◇ (fderiv ℝ f y e₁) (fderiv ℝ f y e₁)=1 ∧
      ◇ (fderiv ℝ f y e₀) (fderiv ℝ f y e₁)=0)
    (x : E) (hx : x∈O) :
    ∃ A : E≃ₜ E,(∃ L : E→L[ℝ]E,∀ y,A y=L y+A 0) ∧ f =ᶠ[𝓝 x] A := by
  obtain ⟨r,rpos,subset⟩ := Metric.isOpen_iff.mp op x hx
  let B := ball x r
  have bx : x∈B := mem_ball_self rpos
  have bp : IsPreconnected B := (convex_ball x r).isPreconnected
  let L := fderiv ℝ f x
  let c := f x-L x
  let g (z : E) := L z+c
  have gc : Continuous g := L.continuous.add continuous_const
  have gd (z : E) : HasFDerivAt g L z := by
    simpa only [g] using L.hasFDerivAt.add_const c
  have read (z : E) (hz : z∈B) : fderiv ℝ f z=L :=
    isOpen_ball.is_const_of_fderiv_eq_zero bp ((smooth.fderiv_of_isOpen op (m:=1) (by norm_num)).differentiableOn one_ne_zero |>.mono subset)
      (fun y hy=>the_physical_orthogonal_chart_change_has_no_second_derivative op smooth physical y (subset hy)) hz bx
  have fg : B.EqOn f g :=
    isOpen_ball.eqOn_of_fderiv_eq bp ((smooth.differentiableOn two_ne_zero).mono subset)
      (fun z _=>(gd z).differentiableAt.differentiableWithinAt)
      (fun z hz=>(read z hz).trans (gd z).fderiv.symm) bx (by change f x=L x+(f x-L x); abel)
  let u := L e₀
  let v := L e₁
  let Δ := u.1*v.2-u.2*v.1
  obtain ⟨uu,vv,uv⟩ := physical x hx
  have nz : Δ≠0 := physical_flat_angular_det_nonzero uu vv uv
  let k (z : E) : E :=
    ( (v.2*(z.1-c.1)-v.1*(z.2-c.2))/Δ, (u.1*(z.2-c.2)-u.2*(z.1-c.1))/Δ )
  have kc : Continuous k := by unfold k; fun_prop
  have left (z : E) : k (g z)=z := by
    unfold g k
    rw [physical_flat_angular_linear_on_basis]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add,Prod.fst_smul,Prod.snd_smul,smul_eq_mul] <;>
      field_simp [nz] <;> dsimp [Δ] <;> ring
  have right (z : E) : g (k z)=z := by
    have E₀ : L e₀=u := rfl
    have E₁ : L e₁=v := rfl
    unfold g
    rw [physical_flat_angular_linear_on_basis,E₀,E₁]
    let A₀ := v.2*(z.1-c.1)-v.1*(z.2-c.2)
    let A₁ := u.1*(z.2-c.2)-u.2*(z.1-c.1)
    apply Prod.ext
    · change (A₀/Δ)*u.1+(A₁/Δ)*v.1+c.1=z.1
      calc
        _=(A₀*u.1+A₁*v.1)/Δ+c.1 := by ring
        _=(Δ*(z.1-c.1))/Δ+c.1 := by
          have h : A₀*u.1+A₁*v.1=Δ*(z.1-c.1) := by dsimp [A₀,A₁,Δ]; ring
          rw [h]
        _=(Δ/Δ)*(z.1-c.1)+c.1 := by ring
        _=_ := by rw [div_self nz,one_mul,sub_add_cancel]
    · change (A₀/Δ)*u.2+(A₁/Δ)*v.2+c.2=z.2
      calc
        _=(A₀*u.2+A₁*v.2)/Δ+c.2 := by ring
        _=(Δ*(z.2-c.2))/Δ+c.2 := by
          have h : A₀*u.2+A₁*v.2=Δ*(z.2-c.2) := by dsimp [A₀,A₁,Δ]; ring
          rw [h]
        _=(Δ/Δ)*(z.2-c.2)+c.2 := by ring
        _=_ := by rw [div_self nz,one_mul,sub_add_cancel]
  let A : E≃ₜ E := ⟨⟨g,k,left,right⟩,gc,kc⟩
  have affine (z : E) : A z=L z+A 0 := by
    change L z+c=L z+(L 0+c)
    rw [map_zero,zero_add]
  refine ⟨A,⟨L,affine⟩,?_⟩
  filter_upwards [ball_mem_nhds x rpos] with y hy using fg hy

variable {X : Type*} [TopologicalSpace X]

theorem the_same_physical_flat_euclidean_rooms_supply_the_entire_affine_atlas_without_an_extra_transition
    (A : X→OpenPartialHomeomorph X E) (own : ∀ i,i∈(A i).source)
    (smooth : ∀ i j,ContDiffOn ℝ 2 (A j ∘ (A i).symm) ((A i).target∩(A i).symm ⁻¹' (A j).source))
    (price : ∀ i j,∀ y∈(A i).target∩(A i).symm ⁻¹' (A j).source,
      let L := fderiv ℝ (A j ∘ (A i).symm) y
      ◇ (L e₀) (L e₀)=1 ∧ ◇ (L e₁) (L e₁)=1 ∧ ◇ (L e₀) (L e₁)=0) :
    Nonempty (ActualNativeAngularLocallyAffineChartAtlas X) := by
  refine ⟨⟨A,own,?_⟩⟩
  intro i j x hx
  let O := (A i).target∩(A i).symm ⁻¹' (A j).source
  have op : IsOpen O := (A i).symm.continuousOn.isOpen_inter_preimage (A i).open_target (A j).open_source
  have hit : A i x∈O := ⟨(A i).map_source hx.1,by change (A i).symm (A i x)∈(A j).source; rw [(A i).left_inv hx.1]; exact hx.2⟩
  obtain ⟨G,aff,eg⟩ :=
    the_same_genuine_two_dimensional_euclidean_overlap_is_one_affine_homeomorphism_as_a_local_germ op (smooth i j) (price i j) (A i x) hit
  have cg : ContinuousAt (A i : X→E) x := (A i).continuousOn.continuousAt ((A i).open_source.mem_nhds hx.1)
  refine ⟨G,aff,?_⟩
  filter_upwards [eg.comp_tendsto cg,(A i).open_source.mem_nhds hx.1] with y read rr
  change A j ((A i).symm (A i y))=G (A i y) at read
  rwa [(A i).left_inv rr] at read

#print axioms the_same_genuine_two_dimensional_euclidean_overlap_is_one_affine_homeomorphism_as_a_local_germ
#print axioms the_same_physical_flat_euclidean_rooms_supply_the_entire_affine_atlas_without_an_extra_transition
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
