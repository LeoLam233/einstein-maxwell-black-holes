import TOD4_GRAPH_FACE_ACTUAL_ANGULAR_HOMOGENEITY_R4
import TOD4_GRAPH_FACE_ACTUAL_NORMAL_BALL_BUFFER
import TOD4_GRAPH_ACTUAL_FACE_FLAT_EXTENSION_DERIVATIVE_R3
import TOD4_GRAPH_FACE_ACTUAL_FLAT_SWITCH_QUADRATIC_R6

/-! Extension by zero across a genuine single axis face. It is
enough to pay a quadratic zero for every iterated ordinary word;
no mixed trace or formal analytic expansion is assumed. -/
namespace EMClassification.Tod4
open Set Filter Function Metric TopologicalSpace
open scoped Topology ContDiff BigOperators
noncomputable section

def actualFaceSinglePositive (k : Ix4) : Opens SpaceTimeModel :=
  ⟨{x | 0<x k},isOpen_lt continuous_const
    (show SpaceTimeModel→L[ℝ]ℝ from PiLp.proj 2 (fun _ : Ix4=>ℝ) k).continuous⟩

def actualFaceSingleZeroExtension (k : Ix4) (f : SpaceTimeModel→ℝ) : SpaceTimeModel→ℝ :=
  fun x=>if 0<x k then f x else 0

set_option maxHeartbeats 1600000 in
theorem actualFace_same_single_zero_extension_is_smooth
    (k : Ix4) (f : SpaceTimeModel→ℝ) (O : Opens SpaceTimeModel)
    (h : ContDiffOn ℝ ∞ f (O ⊓ actualFaceSinglePositive k : Opens SpaceTimeModel))
    (quad : ∀ p∈O,p k=0→∀ I : List Ix4,∃ C≥0,
      ∀ᶠ y in 𝓝 p,0<y k→|actualFaceAxisWord actualFaceAmbientAxis I f y|≤C*(y k)^2) :
    ContDiffOn ℝ ∞ (actualFaceSingleZeroExtension k f) O := by
  let V := O ⊓ actualFaceSinglePositive k
  let W := fun (I : List Ix4)=>actualFaceSingleZeroExtension k (actualFaceAxisWord actualFaceAmbientAxis I f)
  let dual : Ix4→(SpaceTimeModel→L[ℝ]ℝ) := fun i=>PiLp.proj 2 (fun _ : Ix4=>ℝ) i
  let A : List Ix4→SpaceTimeModel→(SpaceTimeModel→L[ℝ]ℝ) :=
    fun I x=>∑ i : Ix4,W (i::I) x • dual i
  have dw (I : List Ix4) (x : SpaceTimeModel) (hx : x∈O) : HasFDerivAt (W I) (A I x) x := by
    rcases lt_trichotomy (x k) 0 with neg|zero|pos
    · have nx : ¬0<x k := not_lt.mpr neg.le
      have W0 : W I x=0 := by simp [W,actualFaceSingleZeroExtension,nx]
      have A0 : A I x=0 := by simp [A,W,actualFaceSingleZeroExtension,nx]
      rw [A0]
      apply actualGraph_quadratic_flat_has_zero_fderiv _ _ 0 (by norm_num) W0
      have N : ∀ᶠ y in 𝓝 x,y k<0 :=
        (isOpen_lt (dual k).continuous continuous_const).mem_nhds neg
      filter_upwards [N] with y hy
      have n : ¬0<y k := not_lt.mpr hy.le
      simp [W,actualFaceSingleZeroExtension,n]
    · have nx : ¬0<x k := by rw [zero]; norm_num
      have W0 : W I x=0 := by simp [W,actualFaceSingleZeroExtension,nx]
      have A0 : A I x=0 := by simp [A,W,actualFaceSingleZeroExtension,nx]
      obtain ⟨C,C₀,B⟩ := quad x hx zero I
      rw [A0]
      apply actualGraph_quadratic_flat_has_zero_fderiv _ _ C C₀ W0
      filter_upwards [B] with y hy
      by_cases n : 0<y k
      · have b := hy n
        have p : |y k|≤‖y-x‖ := by
          have D := PiLp.norm_apply_le (y-x) k
          change ‖y k-x k‖≤‖y-x‖ at D
          simpa only [zero,sub_zero,Real.norm_eq_abs] using D
        have q := pow_le_pow_left₀ (abs_nonneg (y k)) p 2
        rw [sq_abs] at q
        simpa only [W,actualFaceSingleZeroExtension,n,ite_true,Real.norm_eq_abs] using
          b.trans (mul_le_mul_of_nonneg_left q C₀)
      · have R : 0≤C*‖y-x‖^2 := mul_nonneg C₀ (sq_nonneg _)
        simpa only [W,actualFaceSingleZeroExtension,n,ite_false,norm_zero] using R
    · have xv : x∈V := ⟨hx,pos⟩
      have K : W I=ᶠ[𝓝 x] actualFaceAxisWord actualFaceAmbientAxis I f :=
        (V.isOpen.eventually_mem xv).mono (fun y hy=>by
          have p : 0<y k := hy.2
          exact ite_eq_left p)
      have dc := (actualFace_actualAxisWord_is_smooth actualFaceAmbientAxis I V f h).contDiffAt
        (V.isOpen.mem_nhds xv)
      have t : fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I f) x=A I x := by
        apply ContinuousLinearMap.ext
        intro z
        conv_lhs => rw [←actualFaceAmbientAxis_sum z,map_sum]
        unfold A
        rw [_root_.sum_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul,_root_.smul_apply]
        change z i*fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I f) x (actualFaceAmbientAxis i)=W (i::I) x*z i
        rw [show W (i::I) x=fderiv ℝ (actualFaceAxisWord actualFaceAmbientAxis I f) x (actualFaceAmbientAxis i)
          by simp only [W,actualFaceSingleZeroExtension,pos,ite_true,actualFaceAxisWord],mul_comm]
      have D := (dc.differentiableAt (by simp)).hasFDerivAt
      rw [t] at D
      exact D.congr_of_eventuallyEq K
  have all (n : ℕ) : ∀ I,ContDiffOn ℝ (n:WithTop ENat) (W I) O := by
    induction n with
    | zero =>
      intro I
      exact contDiffOn_zero.mpr (fun x hx=>(dw I x hx).continuousAt.continuousWithinAt)
    | succ n ih =>
      intro I
      rw [Nat.cast_succ]
      have H : ContDiffOn ℝ (n:WithTop ENat) (A I) O := by
        unfold A
        have b (i : Ix4) : ContDiffOn ℝ (n:WithTop ENat) (fun x=>W (i::I) x • dual i) O :=
          (ih (i::I)).smul contDiffOn_const
        have q : (fun x=>∑ i : Ix4,W (i::I) x • dual i)=
            (fun x=>W (0::I) x • dual 0+
              (W (1::I) x • dual 1+(W (2::I) x • dual 2+W (3::I) x • dual 3))) := by
          funext x
          rw [Fin.sum_univ_four]
          abel
        rw [q]
        exact (b 0).add ((b 1).add ((b 2).add (b 3)))
      have H' : ContDiffOn ℝ (n:WithTop ENat) (fderiv ℝ (W I)) O :=
        H.congr (fun x hx=>(dw I x hx).fderiv)
      exact (contDiffOn_succ_iff_fderiv_of_isOpen O.isOpen).mpr
        ⟨fun x hx=>(dw I x hx).differentiableAt.differentiableWithinAt,by simp,H'⟩
  change ContDiffOn ℝ ∞ (W []) O
  rw [contDiffOn_infty]
  exact fun n=>all n []

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualFace_same_single_zero_extension_is_smooth
