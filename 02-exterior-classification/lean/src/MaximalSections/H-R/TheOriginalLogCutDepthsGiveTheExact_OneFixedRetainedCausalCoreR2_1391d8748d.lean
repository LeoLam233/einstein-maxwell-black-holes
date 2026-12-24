import C30RTod5TheSameGenuineNativeClockWindowsGenerateTheOriginalCutAndItsPhysicalShellsR4
import C30RTod5TheActualPhysicalFillingBandsRunBetweenTwoIdenticalRetainedRimsAndCoverTheWholeComplementR2

namespace EMClassification.Tod4
open Set Filter Function TopologicalSpace
open scoped Topology ContDiff Manifold
noncomputable section
set_option autoImplicit false

def c30rTod5PhysicalDepthRadius (outer : Bool) (b : ℝ) : ℝ :=
  if outer then Real.exp b else Real.exp (-b)

def c30rTod5PhysicalDepthGap (outer : Bool) (cut b : ℝ) : ℝ :=
  if outer then c30rTod5PhysicalDepthRadius outer cut-c30rTod5PhysicalDepthRadius outer b
  else c30rTod5PhysicalDepthRadius outer b-c30rTod5PhysicalDepthRadius outer cut

def c30rTod5OriginalRatioScale (outer : Bool) (c : ℝ) : ℝ :=
  if outer then c30rTod5PhysicalDepthRadius outer c/3 else 4*c30rTod5PhysicalDepthRadius outer c

/-- On each of the original end charts, its logarithmic label
gives the physical cutoff radius and the exact normalized scale
for the annular switch. For the AF model the three positive
distances are R, 2R and 5R/2 from 3R. For either inner model
they are ε/4, 3ε/4 and ε from ε/4. The fixed old reference depth
is already strictly outside the whole buffer for every late cut. -/
theorem c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
    (outer : Bool) (b h c : ℝ) (bh : b<h) (hc : h+Real.log 8<c) :
    let ρ := c30rTod5PhysicalDepthRadius outer
    let gap := c30rTod5PhysicalDepthGap outer c
    let s := c30rTod5OriginalRatioScale outer c
    let g := (gap b)⁻¹
    let lo := g*(if outer then s else s/4)
    let hi := g*(if outer then 2*s else 3*s/4)
    let top := g*(if outer then 5*s/2 else s)
    0<s ∧ 0<g ∧ gap c=0 ∧ StrictAnti gap ∧ g*gap b=1 ∧
      0<lo ∧ lo<hi ∧ hi<top ∧ top<g*gap h ∧ g*gap h<1 ∧
      ∀ (φ : ℝ→ℝ) (v : ℝ),
        φ b=1 →
        (∀ x,let t : ℝ := if outer then 1 else -1
          φ x=v*(Real.exp (t*x)-Real.exp (t*c))) →
        |v|=g ∧ ∀ x,φ x=g*gap x := by
  have l8 : 0<Real.log (8:ℝ) := Real.log_pos (by norm_num)
  have hC : h<c := by linarith only [hc,l8]
  cases outer with
  | false =>
    intro ρ gap s g lo hi top
    have hr : Real.exp (-c)<Real.exp (-h) := Real.exp_lt_exp.mpr (by linarith only [hC])
    have hg : Real.exp (-h)<Real.exp (-b) := Real.exp_lt_exp.mpr (by linarith only [bh])
    have lg : Real.exp (-c)*8<Real.exp (-h) := by
      have v := Real.exp_lt_exp.mpr (show -c+Real.log 8< -h by linarith only [hc])
      simpa only [Real.exp_add,Real.exp_log (show 0<(8:ℝ) by norm_num)] using v
    let w := Real.exp (-b)-Real.exp (-c)
    have wp : 0<w := sub_pos.mpr (hr.trans hg)
    have sP : 0<s := mul_pos (by norm_num) (Real.exp_pos _)
    have gP : 0<g := inv_pos.mpr wp
    have anti : StrictAnti gap := by
      intro y z yz
      change Real.exp (-z)-Real.exp (-c)<Real.exp (-y)-Real.exp (-c)
      exact sub_lt_sub_right (Real.exp_lt_exp.mpr (neg_lt_neg yz)) _
    have one : g*gap b=1 := inv_mul_cancel₀ wp.ne'
    refine ⟨sP,gP,sub_self _,anti,one,?_,?_,?_,?_,?_,?_⟩
    · exact mul_pos gP (div_pos sP (by norm_num))
    · apply mul_lt_mul_of_pos_left _ gP
      change s/4<3*s/4
      linarith only [sP]
    · apply mul_lt_mul_of_pos_left _ gP
      change 3*s/4<s
      linarith only [sP]
    · apply mul_lt_mul_of_pos_left _ gP
      change 4*Real.exp (-c)<Real.exp (-h)-Real.exp (-c)
      linarith only [lg,Real.exp_pos (-c)]
    · rw [←one]
      exact mul_lt_mul_of_pos_left (anti bh) gP
    · intro φ v f F
      have Eq : ∀ x,φ x=v*gap x := by
        intro x
        change φ x=v*(Real.exp (-x)-Real.exp (-c))
        simpa only [Bool.false_eq_true,↓reduceIte,neg_one_mul,c30rTod5PhysicalDepthGap,
          c30rTod5PhysicalDepthRadius] using F x
      have hv : v*w=1 := (Eq b).symm.trans f
      have ev : v=g := by
        change v=w⁻¹
        calc
          v=(v*w)*w⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ wp.ne',mul_one]
          _=w⁻¹ := by rw [hv,one_mul]
      exact ⟨by rw [ev,abs_of_pos gP],fun x=>by rw [Eq,ev]⟩
  | true =>
    intro ρ gap s g lo hi top
    have hr : Real.exp h<Real.exp c := Real.exp_lt_exp.mpr hC
    have hg : Real.exp b<Real.exp h := Real.exp_lt_exp.mpr bh
    have lg : Real.exp h*8<Real.exp c := by
      have v := Real.exp_lt_exp.mpr hc
      simpa only [Real.exp_add,Real.exp_log (show 0<(8:ℝ) by norm_num)] using v
    let w := Real.exp c-Real.exp b
    have wp : 0<w := sub_pos.mpr (hg.trans hr)
    have sP : 0<s := div_pos (Real.exp_pos _) (by norm_num)
    have gP : 0<g := inv_pos.mpr wp
    have anti : StrictAnti gap := by
      intro y z yz
      change Real.exp c-Real.exp z<Real.exp c-Real.exp y
      exact sub_lt_sub_left (Real.exp_lt_exp.mpr yz) _
    have one : g*gap b=1 := inv_mul_cancel₀ wp.ne'
    refine ⟨sP,gP,sub_self _,anti,one,?_,?_,?_,?_,?_,?_⟩
    · exact mul_pos gP sP
    · apply mul_lt_mul_of_pos_left _ gP
      change s<2*s
      linarith only [sP]
    · apply mul_lt_mul_of_pos_left _ gP
      change 2*s<5*s/2
      linarith only [sP]
    · apply mul_lt_mul_of_pos_left _ gP
      change 5*(Real.exp c/3)/2<Real.exp c-Real.exp h
      linarith only [lg,Real.exp_pos c]
    · rw [←one]
      exact mul_lt_mul_of_pos_left (anti bh) gP
    · intro φ v f F
      have Eq (x : ℝ) : φ x=(-v)*gap x := by
        have X : φ x=v*(Real.exp x-Real.exp c) := by simpa only [↓reduceIte,one_mul] using F x
        rw [X]
        change v*(Real.exp x-Real.exp c)=(-v)*(Real.exp c-Real.exp x)
        ring
      have hv : (-v)*w=1 := (Eq b).symm.trans f
      have ev : -v=g := by
        change -v=w⁻¹
        calc
          -v=(-v*w)*w⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ wp.ne',mul_one]
          _=w⁻¹ := by rw [hv,one_mul]
      exact ⟨by rw [←abs_neg v,ev,abs_of_pos gP],fun x=>by rw [Eq,ev]⟩

/-- The unchanged compact reference cutoff is chosen before the
actual causal tube. Each later filling can put its material
attachments at that same physical reference. The apparent change
in the clipped radius is only its exact signed normalization. -/
theorem c30rTod5_the_identical_fixed_reference_cut_is_the_retained_original_part_of_every_late_physical_filling
    {Q I : Type*} [TopologicalSpace Q] [Fintype I]
    {Y : I→Type*} [∀ i,TopologicalSpace (Y i)]
    (e : ∀ i,OpenPartialHomeomorph Q (ℝ×Y i))
    (b h c : I→ℝ) (bh : ∀ i,b i<h i) (hc : ∀ i,h i+Real.log 8<c i)
    (outer : I→Bool) (φ : I→ℝ→ℝ) (v : I→ℝ)
    (X : C30RTod5SamePhysicalCutRadius e c φ)
    (price : ∀ i,φ i (b i)=1)
    (read : ∀ i x,let t : ℝ := if outer i then 1 else -1
      φ i x=v i*(Real.exp (t*x)-Real.exp (t*c i))) :
    let K := c30rTod5SameOriginalCut e c
    let ρ := fun i=>φ i (h i)
    let g := fun i=>(c30rTod5PhysicalDepthGap (outer i) (c i) (b i))⁻¹
    let s := fun i=>c30rTod5OriginalRatioScale (outer i) (c i)
    let top := fun i=>g i*(if outer i then 5*s i/2 else s i)
    (∀ i,|v i|=g i ∧ 0<g i ∧ 0<s i ∧ top i<ρ i ∧ ρ i<1) ∧
    (∀ i q,q∈(e i).source→
      X.radius q=min 1 (max 0 (g i*c30rTod5PhysicalDepthGap (outer i) (c i) ((e i q).1)))) ∧
    (Subtype.val : K→Q) '' (⋃ i,{q:K | q.val∈(e i).source ∧ X.radius q.val<ρ i})ᶜ=
      c30rTod5SameOriginalCut e h := by
  intro K ρ g s top
  have l₀ : 0<Real.log (8:ℝ) := Real.log_pos (by norm_num)
  have late (i : I) := c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
    (outer i) (b i) (h i) (c i) (bh i) (hc i)
  have formula (i : I) : |v i|=g i ∧ ∀ x,φ i x=g i*c30rTod5PhysicalDepthGap (outer i) (c i) x :=
    (late i).2.2.2.2.2.2.2.2.2.2 (φ i) (v i) (price i) (read i)
  have gp (i : I) : 0<g i := (late i).2.1
  have a (i : I) : StrictAnti (φ i) := by
    intro x y XY
    simp only [(formula i).2]
    exact mul_lt_mul_of_pos_left ((late i).2.2.2.1 XY) (gp i)
  have rise (i : I) : top i<ρ i ∧ ρ i<1 := by
    change top i<φ i (h i) ∧ φ i (h i)<1
    rw [(formula i).2]
    exact ⟨(late i).2.2.2.2.2.2.2.2.1,(late i).2.2.2.2.2.2.2.2.2.1⟩
  have pos (i : I) : 0<ρ i := by
    change 0<φ i (h i)
    have Z : φ i (c i)=0 := ((formula i).2 _).trans (by rw [(late i).2.2.1,mul_zero])
    rw [←Z]
    exact a i (by linarith only [hc i,l₀])
  refine ⟨fun i=>⟨(formula i).1,gp i,(late i).1,(rise i).1,(rise i).2⟩,?_,?_⟩
  · intro i q Q
    rw [X.exactClippedRadius i _ Q,(formula i).2]
  have detect (i : I) (q : Q) (Qq : q∈(e i).source) : X.radius q<ρ i ↔ h i<(e i q).1 := by
    rw [X.exactClippedRadius i _ Qq,min_lt_iff,max_lt_iff]
    constructor
    · intro H
      have H := (H.resolve_left (not_lt_of_ge (rise i).2.le)).2
      by_contra! hY
      exact (not_lt_of_ge ((a i).antitone hY)) H
    · intro H
      exact Or.inr ⟨pos i,a i H⟩
  ext q
  constructor
  · rintro ⟨q,Q,rfl⟩
    intro Y
    obtain ⟨i,I⟩ := mem_iUnion.mp Y
    exact Q (mem_iUnion.mpr ⟨i,I.1,(detect i q.val I.1).mpr I.2⟩)
  · intro Qq
    have Kq : q∈K := by
      intro Y
      obtain ⟨i,I⟩ := mem_iUnion.mp Y
      have hc : h i<c i := by linarith only [hc i,l₀]
      exact Qq (mem_iUnion.mpr ⟨i,I.1,hc.trans I.2⟩)
    refine ⟨⟨q,Kq⟩,?_,rfl⟩
    intro Y
    obtain ⟨i,I⟩ := mem_iUnion.mp Y
    exact Qq (mem_iUnion.mpr ⟨i,I.1,(detect i q I.1).mp I.2⟩)

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.c30rTod5_the_true_log_depths_force_the_actual_fixed_ratio_model_band_scales_and_the_same_old_reference_rim
#print axioms EMClassification.Tod4.c30rTod5_the_identical_fixed_reference_cut_is_the_retained_original_part_of_every_late_physical_filling
