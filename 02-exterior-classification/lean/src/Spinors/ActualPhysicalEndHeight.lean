import integration_tod3.SpinActualSupportedTailDiracDecay
import integration_tod3.RecoveryActualParallelSpinExhaustion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! One actual smooth proper height on the physical cylindrical
manifold, hence genuine compactly supported Dirac cutoffs. Each
end term is glued only after it has become zero on a buffer.
On every far tail the common height is the original cylinder
coordinate; no unrelated global cutoffs are postulated. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory
open scoped Topology Manifold ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def actualSpinDepthProfile (s : ℝ) : ℝ := s*Real.smoothTransition (s-1)

theorem actual_spin_depth_profile_smooth : ContDiff ℝ ∞ actualSpinDepthProfile :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem actual_spin_depth_profile_zero (s : ℝ) (h : s≤1) : actualSpinDepthProfile s=0 := by
  unfold actualSpinDepthProfile
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h),mul_zero]

theorem actual_spin_depth_profile_far (s : ℝ) (h : 2≤s) : actualSpinDepthProfile s=s := by
  unfold actualSpinDepthProfile
  rw [Real.smoothTransition.one_of_one_le (by linarith only [h]),mul_one]

theorem actual_spin_depth_profile_price (s : ℝ) (h : 0≤s) :
    0≤actualSpinDepthProfile s ∧ actualSpinDepthProfile s≤s := by
  unfold actualSpinDepthProfile
  exact ⟨mul_nonneg h (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right h (Real.smoothTransition.le_one _)⟩

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace SpaceModel M]
  [Fintype ι]

structure ActualSpinEndHeightCover (M ι : Type*) [TopologicalSpace M]
    [ChartedSpace SpaceModel M] where
  tail : ι→Set M
  depth : ι→M→ℝ
  tailOpen : ∀ i,IsOpen (tail i)
  depthSmooth : ∀ i,ContMDiffOn CutModel RModel ∞ (depth i) (tail i)
  depthNonnegative : ∀ i x,x∈tail i→0≤depth i x
  sep : ∀ i j,i≠j→Disjoint (tail i) (tail j)
  buffer : ∀ i,closure {x | x∈tail i ∧ 1<depth i x}⊆tail i
  core : ∀ s : ℝ,2≤s→IsCompact (⋃ i,{x | x∈tail i ∧ s<depth i x})ᶜ

def ActualSpinEndHeightCover.localHeight (D : ActualSpinEndHeightCover M ι) (i : ι) (x : M) : ℝ := by
  classical
  exact if x∈D.tail i then actualSpinDepthProfile (D.depth i x) else 0

def ActualSpinEndHeightCover.height (D : ActualSpinEndHeightCover M ι) (x : M) : ℝ :=
  ∑ i, D.localHeight i x

omit [Fintype ι] in
theorem ActualSpinEndHeightCover.localHeight_smooth (D : ActualSpinEndHeightCover M ι) (i : ι) :
    ContMDiff CutModel RModel ∞ (D.localHeight i) := by
  classical
  intro x
  by_cases h : x∈D.tail i
  · have E : D.localHeight i=ᶠ[𝓝 x] (actualSpinDepthProfile ∘D.depth i) := by
      have N : ∀ᶠ y in 𝓝 x,y∈D.tail i := (D.tailOpen i).mem_nhds h
      exact N.mono (fun y hy=>by simp [ActualSpinEndHeightCover.localHeight,hy])
    exact ((actual_spin_depth_profile_smooth.contMDiff.contMDiffAt).comp x
      ((D.depthSmooth i x h).contMDiffAt ((D.tailOpen i).mem_nhds h))).congr_of_eventuallyEq E
  · have N : ∀ᶠ y in 𝓝 x,y∉closure {z : M|z∈D.tail i ∧ 1<D.depth i z} :=
      isClosed_closure.isOpen_compl.mem_nhds (fun H=>h (D.buffer i H))
    have E : D.localHeight i=ᶠ[𝓝 x] fun _=>0 := N.mono (fun y hy=>by
      by_cases q : y∈D.tail i
      · have f : D.depth i y≤1 := le_of_not_gt (fun e=>hy (subset_closure ⟨q,e⟩))
        simp [ActualSpinEndHeightCover.localHeight,q,actual_spin_depth_profile_zero _ f]
      · simp [ActualSpinEndHeightCover.localHeight,q])
    exact contMDiffAt_const.congr_of_eventuallyEq E

theorem ActualSpinEndHeightCover.height_smooth (D : ActualSpinEndHeightCover M ι) :
    ContMDiff CutModel RModel ∞ D.height := by
  classical
  have H (s : Finset ι) : ContMDiff CutModel RModel ∞ (fun x=>∑ i∈s,D.localHeight i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact contMDiff_const
    | @insert i s hi IH =>
      simp only [Finset.sum_insert hi]
      exact (D.localHeight_smooth i).add IH
  exact H Finset.univ

theorem ActualSpinEndHeightCover.height_nonnegative (D : ActualSpinEndHeightCover M ι)
    (x : M) : 0≤D.height x := by
  apply Finset.sum_nonneg
  intro i _
  unfold ActualSpinEndHeightCover.localHeight
  split
  · rename_i h
    exact (actual_spin_depth_profile_price _ (D.depthNonnegative i x h)).1
  · exact le_rfl

theorem ActualSpinEndHeightCover.height_on_end (D : ActualSpinEndHeightCover M ι)
    (i : ι) {x : M} (xT : x∈D.tail i) :
    D.height x=actualSpinDepthProfile (D.depth i x) := by
  classical
  unfold ActualSpinEndHeightCover.height
  rw [Finset.sum_eq_single i]
  · simp [ActualSpinEndHeightCover.localHeight,xT]
  · intro j _ hij
    have h : x∉D.tail j := fun H=>(Set.disjoint_left.mp (D.sep i j hij.symm) xT H)
    simp [ActualSpinEndHeightCover.localHeight,h]
  · intro bad
    exact (bad (Finset.mem_univ _)).elim

theorem ActualSpinEndHeightCover.height_actual_sublevel (D : ActualSpinEndHeightCover M ι)
    (s : ℝ) (hs : 2≤s) :
    {x | D.height x≤s}=(⋃ i,{x | x∈D.tail i ∧ s<D.depth i x})ᶜ := by
  classical
  ext x
  change D.height x≤s ↔ x∉⋃ i,{x | x∈D.tail i ∧ s<D.depth i x}
  constructor
  · intro H h
    obtain ⟨i,xi,si⟩ := mem_iUnion.mp h
    rw [D.height_on_end i xi,actual_spin_depth_profile_far _ (hs.trans si.le)] at H
    exact not_lt_of_ge H si
  · intro H
    by_cases xT : ∃ i,x∈D.tail i
    · obtain ⟨i,xi⟩ := xT
      have di : D.depth i x≤s := le_of_not_gt (fun e=>H (mem_iUnion.mpr ⟨i,xi,e⟩))
      rw [D.height_on_end i xi]
      exact (actual_spin_depth_profile_price _ (D.depthNonnegative i x xi)).2.trans di
    · have e : D.height x=0 := by
        unfold ActualSpinEndHeightCover.height
        apply Finset.sum_eq_zero
        intro i _
        have N : x∉D.tail i := fun h=>xT ⟨i,h⟩
        simp [ActualSpinEndHeightCover.localHeight,N]
      rw [e]
      linarith only [hs]

def actualSpinSmoothTailCutoff (T s : ℝ) : ℝ :=
  1-Real.smoothTransition ((s-T)/T)

theorem actual_spin_smooth_tail_cutoff_profile (T : ℝ) :
    ContDiff ℝ ∞ (actualSpinSmoothTailCutoff T) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem actual_spin_smooth_tail_cutoff_reads (T s : ℝ) (T0 : 0<T) :
    0≤actualSpinSmoothTailCutoff T s ∧ actualSpinSmoothTailCutoff T s≤1 ∧
      (s≤T→actualSpinSmoothTailCutoff T s=1) ∧ (2*T≤s→actualSpinSmoothTailCutoff T s=0) := by
  unfold actualSpinSmoothTailCutoff
  refine ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _),?_⟩
  constructor
  · intro h
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) T0.le),sub_zero]
  · intro h
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ T0).mpr (by linarith only [h])),sub_self]

theorem ActualSpinEndHeightCover.actual_cutoffs_with_original_support
    (D : ActualSpinEndHeightCover M ι) (T : ℝ) (T1 : 1≤T) :
    let χ := fun x : M=>actualSpinSmoothTailCutoff T (D.height x)
    ContMDiff CutModel RModel ∞ χ ∧ HasCompactSupport χ ∧ (∀ x,0≤χ x ∧ χ x≤1) ∧
      (∀ x,D.height x≤T→χ x=1) ∧ (∀ x,2*T≤D.height x→χ x=0) := by
  let χ := fun x : M=>actualSpinSmoothTailCutoff T (D.height x)
  have cχ : ContMDiff CutModel RModel ∞ χ :=
    (actual_spin_smooth_tail_cutoff_profile T).contMDiff.comp D.height_smooth
  have pT : 0<T := zero_lt_one.trans_le T1
  have reads (x : M) := actual_spin_smooth_tail_cutoff_reads T (D.height x) pT
  have C : IsCompact {x | D.height x≤2*T} := by
    rw [D.height_actual_sublevel (2*T) (by linarith only [T1])]
    exact D.core (2*T) (by linarith only [T1])
  have closed : IsClosed {x | D.height x≤2*T} :=
    isClosed_le D.height_smooth.continuous continuous_const
  have H : HasCompactSupport χ := by
    apply C.of_isClosed_subset isClosed_closure
    apply closure_minimal _ closed
    intro x hx
    change D.height x≤2*T
    by_contra! h
    exact hx ((reads x).2.2.2 h.le)
  exact ⟨cχ,H,fun x=>⟨(reads x).1,(reads x).2.1⟩,
    fun x=>(reads x).2.2.1,fun x=>(reads x).2.2.2⟩

#print axioms ActualSpinEndHeightCover.height_smooth
#print axioms ActualSpinEndHeightCover.height_actual_sublevel
#print axioms ActualSpinEndHeightCover.actual_cutoffs_with_original_support
end
end EMClassification.Tod3.SpinEnd