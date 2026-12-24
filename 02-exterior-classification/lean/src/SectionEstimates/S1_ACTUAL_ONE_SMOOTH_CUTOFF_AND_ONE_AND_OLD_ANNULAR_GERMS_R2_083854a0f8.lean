import TOD4_TOD5_S1_ACTUAL_THE_SAME_CUTOFF_AND_COMMON_BLEND_ACCURACY_PAY_BOTH_TRUE_PHYSICAL_RIMS_AND_THE_OLD_TIME_BAND_R2

import TOD4_TOD5_S1_ACTUAL_THE_TRUE_SMOOTH_BASE_PAYS_ONE_COMPACT_CUTOFF_WITH_BOTH_ORIGINAL_CONSTANT_GERMS

namespace EMClassification.Tod4
open Set Filter Function Topology Metric
open scoped Topology ContDiff Manifold
noncomputable section
variable {Q : Type*} [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q]
  [ChartedSpace SpaceModel Q] [IsManifold CutModel ∞ Q]

set_option maxHeartbeats 12000000 in
/-- Select one cutoff and one final value accuracy for the
actual compact transverse graph. The nonsmooth original part
(including the two true signed rims) is in the cutoff-one
germ, the old retained annulus is in the zero germ. An exact
unchanged smooth donor on the old annular neighborhood gives
equality of full germs, rather than just values at its rim. -/
theorem actualS1_its_same_compact_native_smoothing_core_pays_a_single_cutoff_and_all_true_rim_accuracy_with_unchanged_annular_germs
    (K A B P F V : Set Q)
    (KC : IsCompact K) (AC : IsCompact A) (BC : IsCompact B)
    (PC : IsCompact P) (FC : IsCompact F)
    (BK : B⊆K) (PB : P⊆B) (FB : F⊆B) (BA : Disjoint B A)
    (VO : IsOpen V) (AV : A⊆V)
    (old clock : Q→ℝ) (clockC : ContinuousOn clock K)
    (Pneg : ∀ y∈P,clock y<0) (Fpos : ∀ y∈F,0<clock y)
    (ρ : ℝ) (ρ₀ : 0<ρ) :
    ∃ χ : Q→ℝ,ContMDiff CutModel RModel ∞ χ∧HasCompactSupport χ∧
      (∀ y,χ y∈Icc (0:ℝ) 1)∧(∀ y∈B,χ=ᶠ[𝓝 y](fun _=>1))∧
      (∀ y∈A,χ=ᶠ[𝓝 y](fun _=>0))∧
      ∀ a>0,∃ ε₀>0,∀ ε∈Ioo (0:ℝ) ε₀,
        let moved := fun y=>old y-ε*(χ y*Real.sinh (a*clock y))
        (∀ y∈K,|moved y-old y|≤ρ/6)∧
        ∃ d>0,∀ h : Q→ℝ,(∀ y∈K,|h y-moved y|≤d)→EqOn h moved V→
          (∀ y∈K,|h y-old y|≤ρ/3)∧
          (∀ y∈P,old y<h y)∧(∀ y∈F,h y<old y)∧
          ∀ y∈A,h=ᶠ[𝓝 y]old := by
  classical
  let _ : LocallyCompactSpace Q := ChartedSpace.locallyCompactSpace SpaceModel Q
  have dis : B⊆Aᶜ := fun x X a=>Set.disjoint_left.mp BA X a
  obtain ⟨S,SC,Scl,BI,SA⟩ := exists_compact_closed_between BC AC.isClosed.isOpen_compl dis
  obtain ⟨b,one,zero,values⟩ := exists_contMDiffMap_one_nhds_of_subset_interior CutModel
    (n:=(⊤ : ENat)) BC.isClosed BI
  let χ : Q→ℝ := b
  have sup : tsupport χ⊆S := closure_minimal (fun y Y=>by
    by_contra E
    exact Y (zero y E)) Scl
  have one' (y : Q) (Y : y∈B) : χ=ᶠ[𝓝 y](fun _=>1) := one.filter_mono (nhds_le_nhdsSet Y)
  have zero' (y : Q) (Y : y∈A) : χ=ᶠ[𝓝 y](fun _=>0) := by
    have n : y∉tsupport χ := fun Z=>SA (sup Z) Y
    filter_upwards [isClosed_closure.isOpen_compl.eventually_mem n] with p P
    exact notMem_support.mp (fun S=>P (subset_closure S))
  refine ⟨χ,b.contMDiff,SC.of_isClosed_subset (isClosed_tsupport _) sup,values,one',zero',?_⟩
  intro a a₀
  let A0 : Q→ℝ := fun y=>|Real.sinh (a*clock y)|
  have M : ContinuousOn A0 K :=
    (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul clockC)).abs
  obtain ⟨M₀,Mb⟩ := (KC.image_of_continuousOn M).bddAbove
  let M' := max 1 M₀
  have mp : 0<M' := zero_lt_one.trans_le (le_max_left _ _)
  let ε₀ := ρ/(6*M')
  refine ⟨ε₀,div_pos ρ₀ (mul_pos (by norm_num) mp),?_⟩
  intro ε E
  let moved : Q→ℝ := fun y=>old y-ε*(χ y*Real.sinh (a*clock y))
  have travel (y : Q) (Y : y∈K) : |moved y-old y|≤ρ/6 := by
    have A : A0 y≤M' := (Mb ⟨y,Y,rfl⟩).trans (le_max_right _ _)
    have eM : ε*M'≤ρ/6 := by
      have q := (lt_div_iff₀ (mul_pos (by norm_num) mp)).mp E.2
      have Q : ε*(6*M')=6*(ε*M') := by ring
      rw [Q] at q
      linarith only [q]
    calc
      |moved y-old y|≤|ε*Real.sinh (a*clock y)| :=
        actualS1_the_true_base_cutoff_does_not_increase_the_signed_sinh_vertical_displacement
          (old y) (clock y) (χ y) a ε (values y).1 (values y).2
      _=ε*A0 y := by simp only [A0,abs_mul,abs_of_pos E.1]
      _≤ε*M' := mul_le_mul_of_nonneg_left A E.1.le
      _≤ρ/6 := eM
  have χr (y : Q) (Y : y∈P∪F) : χ y=1 :=
    (one' y (Y.elim (fun P=>PB P) (fun F=>FB F))).eq_of_nhds
  obtain ⟨d,d₀,fit⟩ :=
    actualS1_one_native_blend_height_tolerance_keeps_the_real_compact_rims_and_original_time_frontier
      K P F PC FC (PB.trans BK) (FB.trans BK) old clock χ old old
      (clockC.mono (PB.trans BK)) (clockC.mono (FB.trans BK)) Pneg Fpos
      (fun _ _=>rfl) (fun _ _=>rfl) χr ρ a ε ρ₀ a₀ E.1 travel
  refine ⟨travel,d,d₀,?_⟩
  intro h err untouched
  obtain ⟨all,up,down⟩ := fit h err
  refine ⟨all,up,down,?_⟩
  intro y Y
  filter_upwards [VO.eventually_mem (AV Y),zero' y Y] with w W Z
  rw [untouched W]
  change old w-ε*(χ w*Real.sinh (a*clock w))=old w
  rw [show χ w=0 from Z,zero_mul,mul_zero,sub_zero]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.actualS1_its_same_compact_native_smoothing_core_pays_a_single_cutoff_and_all_true_rim_accuracy_with_unchanged_annular_germs
