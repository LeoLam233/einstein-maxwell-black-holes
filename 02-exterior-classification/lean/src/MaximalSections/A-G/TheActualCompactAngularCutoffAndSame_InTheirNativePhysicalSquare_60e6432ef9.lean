import C30RTod5TheSameActualMeasuredCompactAngularBodyHasItsOwnInjectiveSmoothTrialSpaceInsideTheTruePhysicalL2R2
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

namespace EMClassification.Tod4
open Set Function MeasureTheory Topology Filter
open scoped Topology Manifold ContDiff NNReal
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "Ω" => (ℝ×ℝ)
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "I₁" => 𝓘(ℝ,ℝ)
variable {Y:Type*}[TopologicalSpace Y][ChartedSpace Ω Y]

/-- This is the exact local scalar used for Rellich on one true square
of the original compact screen. Its smooth transition to zero is paid
by the genuine support of the partition, not by an independent
extension of the physical trial function at the corner of a square. -/
theorem c30rTod5_the_original_compact_partition_piece_has_a_smooth_zero_extension_with_the_true_first_native_product_jets
    (e:OpenPartialHomeomorph Y Ω) (es:ContMDiffOn I₂ I₂ ∞ e.symm e.target)
    (χ u:Y→ℝ)(cs:ContMDiff I₂ I₁ ∞ χ)(us:ContMDiff I₂ I₁ ∞ u)
    (χK:HasCompactSupport χ)(χO:tsupport χ⊆e.source) :
    let K:=e '' tsupport χ
    ∃ f:Ω→ℝ,ContDiff ℝ ∞ f ∧ tsupport f⊆K ∧
      (∀y∈e.target,f y=χ (e.symm y)*u (e.symm y)) ∧
      (∀y∈e.target,∀v:Ω,fderiv ℝ f y v=
        χ (e.symm y)*fderiv ℝ (u∘e.symm) y v+u (e.symm y)*fderiv ℝ (χ∘e.symm) y v) ∧
      ∀y∉K,f y=0 := by
  classical
  intro K
  let f:Ω→ℝ:=fun y=>if y∈e.target then χ (e.symm y)*u (e.symm y) else 0
  have Kc:IsCompact K:=χK.image_of_continuousOn (e.continuousOn.mono χO)
  have KT:K⊆e.target:=by rintro y ⟨z,zs,rfl⟩;exact e.map_source (χO zs)
  have vanish(y:Ω)(ys:y∉K):f y=0:=by
    by_cases h:y∈e.target
    · rw [show f y=χ (e.symm y)*u (e.symm y) from if_pos h]
      have no:e.symm y∉tsupport χ:=fun w=>ys ⟨e.symm y,w,e.right_inv h⟩
      rw [image_eq_zero_of_notMem_tsupport no,zero_mul]
    · exact if_neg h
  have germ(y:Ω)(hy:y∈e.target):f=ᶠ[𝓝 y](fun z=>χ (e.symm z)*u (e.symm z)):=by
    filter_upwards [e.open_target.mem_nhds hy] with z hz
    exact if_pos hz
  have cc(y:Ω)(hy:y∈e.target):ContDiffAt ℝ ∞ (χ∘e.symm) y:=
    ((cs (e.symm y)).comp y (es.contMDiffAt (e.open_target.mem_nhds hy))).contDiffAt
  have cu(y:Ω)(hy:y∈e.target):ContDiffAt ℝ ∞ (u∘e.symm) y:=
    ((us (e.symm y)).comp y (es.contMDiffAt (e.open_target.mem_nhds hy))).contDiffAt
  have fs:ContDiff ℝ ∞ f:=by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy:y∈e.target
    · exact ((cc y hy).mul (cu y hy)).congr_of_eventuallyEq (germ y hy)
    · have nn:y∈Kᶜ:=fun k=>hy (KT k)
      have eq:f=ᶠ[𝓝 y](fun _=>0):=by
        filter_upwards [Kc.isClosed.isOpen_compl.mem_nhds nn] with z hz
        exact vanish z hz
      exact contDiffAt_const.congr_of_eventuallyEq eq
  have supp:tsupport f⊆K:=closure_minimal
    (fun y hy=>by by_contra hn;exact hy (vanish y hn)) Kc.isClosed
  refine ⟨f,fs,supp,fun z hz=>if_pos hz,?_,vanish⟩
  intro y hy v
  let A:=fderiv ℝ (χ∘e.symm) y
  let B:=fderiv ℝ (u∘e.symm) y
  have ha:HasFDerivAt (χ∘e.symm) A y:=((cc y hy).differentiableAt (by simp)).hasFDerivAt
  have hb:HasFDerivAt (u∘e.symm) B y:=((cu y hy).differentiableAt (by simp)).hasFDerivAt
  have dh:=ha.mul hb
  have k:=((dh.congr_of_eventuallyEq (germ y hy)).fderiv)
  exact congrArg (fun F:Ω→L[ℝ]ℝ=>F v) k
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_compact_partition_piece_has_a_smooth_zero_extension_with_the_true_first_native_product_jets
