import C30RTod5TheActualCompactAngularTestHasAnExactLinearFunctionalOnTheSamePhysicalAreaL2R2
import Mathlib.Geometry.Manifold.ContMDiff.Basic

namespace EMClassification.Tod4
open Set Function Filter Topology
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "I₂" => 𝓘(ℝ,ℝ×ℝ)
local notation "IE" => 𝓘(ℝ,LabelPlane)
local notation "I₁" => 𝓘(ℝ,ℝ)

variable {Y:Type*} [TopologicalSpace Y][T2Space Y][ChartedSpace (ℝ×ℝ) Y]

def c30rTod5ActualGlobalCompactAngularTest (e:OpenPartialHomeomorph Y LabelPlane) (p:LabelPlane→ℝ):Y→ℝ:=
  e.source.indicator (fun x=>p (e x))

/-- The smooth trial test on the whole original angle is constructed
from the chosen genuine compactly supported local test itself. -/
theorem c30rTod5_the_same_compact_written_angular_test_is_one_global_smooth_trial_with_its_literal_physical_support
    (e:OpenPartialHomeomorph Y LabelPlane)
    (ec:ContMDiffOn I₂ IE ∞ e e.source)
    (p:LabelPlane→ℝ)(ps:ContDiff ℝ ∞ p)(pk:HasCompactSupport p)(pt:tsupport p⊆e.target) :
    let f:=c30rTod5ActualGlobalCompactAngularTest e p
    ContMDiff I₂ I₁ ∞ f ∧ HasCompactSupport f ∧
      tsupport f⊆e.symm '' tsupport p ∧
      (∀z∈e.target,f (e.symm z)=p z) := by
  classical
  intro f
  let K:=e.symm '' tsupport p
  have kc:IsCompact K:=pk.image_of_continuousOn (e.continuousOn_symm.mono pt)
  have sub:K⊆e.source:=by
    intro x hx
    rcases hx with ⟨z,zs,r⟩
    exact r ▸ e.map_target (pt zs)
  have off(x:Y)(hx:x∉K):f x=0:=by
    by_cases X:x∈e.source
    · have h:e x∉tsupport p:=fun y=>hx ⟨e x,y,e.left_inv X⟩
      change e.source.indicator (fun x=>p (e x)) x=0
      rw [indicator_of_mem X,image_eq_zero_of_notMem_tsupport h]
    · exact indicator_of_notMem X _
  have sc:tsupport f⊆K:=closure_minimal (fun x h=>by by_contra q;exact h (off x q)) kc.isClosed
  refine ⟨?_,kc.of_isClosed_subset isClosed_closure sc,sc,?_⟩
  · intro x
    by_cases X:x∈e.source
    · have h:ContMDiffAt I₂ I₁ ∞ (p∘e) x:=
        (ps.contMDiff _).comp _ (ec.contMDiffAt (e.open_source.mem_nhds X))
      exact h.congr_of_eventuallyEq ((e.open_source.eventually_mem X).mono (fun y Y=>
          (show f y=p (e y) from indicator_of_mem Y _)))
    · have hx:x∉K:=fun h=>X (sub h)
      exact contMDiffAt_const.congr_of_eventuallyEq ((kc.isClosed.isOpen_compl.eventually_mem hx).mono off)
  · intro z hz
    change e.source.indicator (fun x=>p (e x)) (e.symm z)=_
    rw [indicator_of_mem (e.map_target hz),e.right_inv hz]

theorem c30rTod5_the_actual_manifold_test_differential_is_zero_away_from_its_true_physical_support
    (f:Y→ℝ)(x:Y)(xoff:x∉tsupport f)(v:TangentSpace I₂ x):
    (show ℝ from mfderiv I₂ I₁ f x v)=0 := by
  have almost:f=ᶠ[𝓝 x] fun _=>0:=notMem_tsupport_iff_eventuallyEq.mp xoff
  rw [almost.mfderiv_eq (I:=I₂) (I':=I₁),mfderiv_const]
  change (tangentSpaceCast I₁ 0 (f x)) (0:ℝ)=0
  exact map_zero _

theorem c30rTod5_the_actual_coordinate_test_differential_is_zero_away_from_its_true_written_support
    {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (f:E→ℝ)(x:E)(off:x∉tsupport f):
    fderiv ℝ f x=0 := by
  have almost:f=ᶠ[𝓝 x] fun _=>0:=notMem_tsupport_iff_eventuallyEq.mp off
  exact (((hasFDerivAt_const (c:=(0:ℝ)) x)).congr_of_eventuallyEq almost).fderiv

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_compact_written_angular_test_is_one_global_smooth_trial_with_its_literal_physical_support
#print axioms EMClassification.Tod4.c30rTod5_the_actual_manifold_test_differential_is_zero_away_from_its_true_physical_support
#print axioms EMClassification.Tod4.c30rTod5_the_actual_coordinate_test_differential_is_zero_away_from_its_true_written_support