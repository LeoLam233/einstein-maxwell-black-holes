import integration_tod3.SpinParallelActual
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Connected.Clopen

/-! C30R L5005–13. The ordinary integrating factor on an actual chart
segment for a parallel spinor's squared norm only uses the equation
within that segment. Its zero alternatives globalize on the same
connected compact-test region, without assuming a global frame. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function
open scoped Topology
noncomputable section

theorem actual_parallel_scalar_path_interval {u a : ℝ→ℝ} (ac : Continuous a)
    {s t : ℝ} (du : ∀ l∈uIcc s t,HasDerivAt u (a l*u l) l) :
    u t=u s*Real.exp (∫ l in s..t,a l) := by
  let M : ℝ→ℝ := fun y=>SpinEnd.spinRayIntegratingFactor s (fun l=>2*a l) y
  have pm (l : ℝ) : 0<M l := SpinEnd.positive_spin_ray_factor _ _ _
  have d (l : ℝ) : HasDerivAt M (a l*M l) l := by
    have Ac : Continuous (fun y=>2*a y) := continuous_const.mul ac
    have H := SpinEnd.spin_ray_factor_derivative s Ac l
    change HasDerivAt M (2*a l/2*M l) l at H
    rw [show 2*a l/2=a l by ring] at H
    exact H
  let C : ℝ→ℝ := fun l=>u l/M l
  have z (l : ℝ) (hl : l∈uIcc s t) : HasDerivAt C 0 l := by
    have D := (du l hl).div (d l) (pm l).ne'
    convert D using 1
    ring
  have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=C) (f':=fun _=>0) (a:=s) (b:=t) z (intervalIntegrable_const (c:=(0:ℝ)))
  have er : u t/M t=u s/M s := by
    apply sub_eq_zero.mp
    simpa [C] using ft.symm
  have start : M s=1 := by simp [M,SpinEnd.spinRayIntegratingFactor]
  rw [start,div_one] at er
  rw [(div_eq_iff (pm t).ne').mp er]
  unfold M SpinEnd.spinRayIntegratingFactor
  rw [intervalIntegral.integral_const_mul]
  congr 2
  ring

theorem actual_parallel_scalar_convex_chart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (W : Set E) (Wc : Convex ℝ W) (u : E→ℝ)
    (A : E→E→ℝ) (Ac : ∀ v,Continuous (fun x=>A x v))
    (ud : ∀ x∈W,DifferentiableAt ℝ u x)
    (D : ∀ x∈W,∀ v,(fderiv ℝ u x) v=A x v*u x)
    {x y : E} (hx : x∈W) (hy : y∈W) : u y=0 ↔ u x=0 := by
  let v := y-x
  let l := fun t : ℝ=>x+t • v
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have eqL : (L : ℝ→E)=(fun t=>t • v) := by funext t; simp [L]
  have hl (t : ℝ) : HasDerivAt l v t := by
    have A₀ := (show HasFDerivAt L L t from L.hasFDerivAt).hasDerivAt
    have B : HasDerivAt (fun t : ℝ=>t • v) v t := by
      simpa only [eqL,show L 1=v by simp [L]] using A₀
    exact B.const_add x
  have hm (r : ℝ) (hr : r∈uIcc (0:ℝ) 1) : l r∈W := by
    rw [uIcc_of_le zero_le_one] at hr
    have K := Wc hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
    simpa only [l,v,smul_sub,sub_smul,one_smul,sub_add_eq_add_sub,add_sub_assoc] using K
  have c : Continuous (fun r=>A (l r) v) :=
    (Ac v).comp (continuous_const.add (continuous_id.smul continuous_const))
  have d (r : ℝ) (hr : r∈uIcc (0:ℝ) 1) :
      HasDerivAt (u ∘ l) (A (l r) v*u (l r)) r := by
    have H := (ud _ (hm r hr)).hasFDerivAt.comp_hasDerivAt r (hl r)
    rwa [D _ (hm r hr) v] at H
  have l0 : l 0=x := by simp [l]
  have l1 : l 1=y := by simp [l,v]
  have eq : u y=u x*Real.exp (∫ r in (0:ℝ)..1,A (l r) v) := by
    simpa only [Function.comp_apply,l0,l1] using actual_parallel_scalar_path_interval c d
  rw [eq,mul_eq_zero]
  exact or_iff_left (Real.exp_ne_zero _)

/-- No global frame is needed. On each chart the same squared amplitude
satisfies its actual path equation; across charts it is already a
single scalar. -/
theorem actual_parallel_scalar_connected_alternative {X : Type*}
    [TopologicalSpace X] [PreconnectedSpace X] (u : X→ℝ) (uc : Continuous u)
    (un : ∀ x,0≤u x)
    (locals : ∀ x,u x=0→∃ W∈𝓝 x,∀ y∈W,u y=0) :
    (∀ x,u x=0) ∨ (∀ x,0<u x) := by
  let Z := u ⁻¹' ({0}:Set ℝ)
  have Zc : IsClosed Z := isClosed_singleton.preimage uc
  have Zo : IsOpen Z := isOpen_iff_mem_nhds.mpr fun x h=>by
    obtain ⟨W,hW,wz⟩ := locals x h
    exact mem_of_superset hW (fun y hy=>wz y hy)
  rcases isClopen_iff.mp (show IsClopen Z from ⟨Zc,Zo⟩) with h|h
  · right
    intro x
    exact lt_of_le_of_ne (un x) (Ne.symm (fun h₀=>notMem_empty x (h ▸ (show x∈Z from h₀))))
  · left
    intro x
    exact (h.symm ▸ mem_univ x : x∈Z)

#print axioms actual_parallel_scalar_path_interval
#print axioms actual_parallel_scalar_convex_chart
#print axioms actual_parallel_scalar_connected_alternative
end
end EMClassification.Tod3.SpinClifford
