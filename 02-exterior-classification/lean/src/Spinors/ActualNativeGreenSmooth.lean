import integration_tod3.SpinActualNativeGreenDivergence
import GEODESIC_ACTUAL_MATRIX_INVERSE_REGULARITY_R2

/-! Smoothness and compact support of the actual native Green current,
using the true local h-derived coefficients. No extension of the
physical positivity condition outside the selected chart is required. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Function Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actual_native_spin_matrix_product_smooth
    (Ω : Set SpaceModel) (P Q : SpaceModel→SpinRealMatrix)
    (p : ∀ i j,ContDiffOn ℝ ∞ (fun x=>P x i j) Ω)
    (q : ∀ i j,ContDiffOn ℝ ∞ (fun x=>Q x i j) Ω) (i j : Ix3) :
    ContDiffOn ℝ ∞ (fun x=>(P x*Q x) i j) Ω := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum (fun a _=>(p i a).mul (q a j))

theorem actual_native_spin_coefficient_smooth
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v) (i k : Ix3) :
    ContDiffOn ℝ ∞ (fun y=>actualNativeSpinFrameGamma h y i k) Ω := by
  let P := fun y=>actualSpinCoframe (h y)
  let F := fun y=>actualSpinFrame (h y)
  obtain ⟨p,f⟩ := actual_native_spin_frames_smooth Ω h H sym pos
  have J (a b : Ix3) : ContDiffOn ℝ ∞ (fun y=>actualNativeSpinConnection h i y a b) Ω :=
    actual_native_spin_matrix_product_smooth Ω
      (fun y=>P y*actualNativeSpinGamma h i y-actualNativeSpinPartialMatrix P i y) F
      (fun a b=>(actual_native_spin_matrix_product_smooth Ω P (actualNativeSpinGamma h i) p
        (actual_native_spin_Gamma_smooth Ω O h H sym pos i) a b).sub
        (actual_native_spin_PartialMatrix_smooth Ω O P p i a b)) f a b
  fin_cases k
  · exact J 1 0
  · exact J 2 0
  · exact J 2 1

theorem actual_native_spin_clV_components_smooth
    (Ω : Set SpaceModel) (V : SpaceModel→Tangent) (z : SpaceModel→Spin)
    (hv : ∀ k,ContDiffOn ℝ ∞ (fun y=>V y k) Ω)
    (hz : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω) (a : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>clV (V y) (z y) a) Ω := by
  have cc (k : Fin 3) (r : Fin 2) : ContDiffOn ℝ ∞ (fun y=>cl k (z y) r) Ω := by
    fin_cases k <;> fin_cases r
    · exact contDiffOn_const.mul (hz 1)
    · exact contDiffOn_const.mul (hz 0)
    · exact hz 1
    · exact (hz 0).neg
    · exact contDiffOn_const.mul (hz 0)
    · exact contDiffOn_const.mul (hz 1)
  have H (k : Fin 3) : ContDiffOn ℝ ∞ (fun y=>(V y k:ℂ)*cl k (z y) a) Ω :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hv k)).mul (cc k a)
  exact ((H 0).add (H 1)).add (H 2)

theorem actual_native_hRe_components_smooth
    (Ω : Set SpaceModel) (z w : SpaceModel→Spin)
    (hz : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (hw : ∀ a,ContDiffOn ℝ ∞ (fun y=>w y a) Ω) :
    ContDiffOn ℝ ∞ (fun y=>hRe (z y) (w y)) Ω := by
  have zr (a : Fin 2) := Complex.reCLM.contDiff.comp_contDiffOn (hz a)
  have zi (a : Fin 2) := Complex.imCLM.contDiff.comp_contDiffOn (hz a)
  have wr (a : Fin 2) := Complex.reCLM.contDiff.comp_contDiffOn (hw a)
  have wi (a : Fin 2) := Complex.imCLM.contDiff.comp_contDiffOn (hw a)
  exact (((zr 0).mul (wr 0)).add ((zi 0).mul (wi 0))).add
    (((zr 1).mul (wr 1)).add ((zi 1).mul (wi 1)))

theorem actual_native_Dirac_components_smooth
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z : SpaceModel→Spin) (hz : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω) (r : Fin 2) :
    ContDiffOn ℝ ∞ (fun y=>actualNativeCovariantDirac h z y r) Ω := by
  obtain ⟨_,F⟩ := actual_native_spin_frames_smooth Ω h H sym pos
  have G (i : Ix3) (k : Fin 3) :
      ContDiffOn ℝ ∞ (fun y=>actualNativeSpinFrameGamma h y i k) Ω :=
    actual_native_spin_coefficient_smooth Ω O h H sym pos i k
  have P (i : Ix3) (k : Fin 2) :
      ContDiffOn ℝ ∞ (fun y=>actualNativeSpinPartial i z y k) Ω :=
    ((hz k).fderiv_of_isOpen O (by simp)).clm_apply contDiffOn_const
  have C (i : Ix3) (k : Fin 2) :
      ContDiffOn ℝ ∞ (fun y=>writtenSpinConnection (actualNativeSpinFrameGamma h y i) (z y) k) Ω := by
    let g (j : Fin 3) : SpaceModel→ℂ := fun y=>(actualNativeSpinFrameGamma h y i j/2:ℝ)
    have gc (j : Fin 3) : ContDiffOn ℝ ∞ (g j) Ω :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn ((G i j).div_const 2)
    have Cc (b : Fin 3) (r' : Fin 2) : ContDiffOn ℝ ∞ (fun y=>cl b (z y) r') Ω := by
      fin_cases b <;> fin_cases r'
      · exact contDiffOn_const.mul (hz 1)
      · exact contDiffOn_const.mul (hz 0)
      · exact hz 1
      · exact (hz 0).neg
      · exact contDiffOn_const.mul (hz 0)
      · exact contDiffOn_const.mul (hz 1)
    have CC (a b : Fin 3) (r' : Fin 2) : ContDiffOn ℝ ∞ (fun y=>cl a (cl b (z y)) r') Ω := by
      fin_cases a <;> fin_cases r'
      · exact contDiffOn_const.mul (Cc b 1)
      · exact contDiffOn_const.mul (Cc b 0)
      · exact Cc b 1
      · exact (Cc b 0).neg
      · exact contDiffOn_const.mul (Cc b 0)
      · exact contDiffOn_const.mul (Cc b 1)
    exact (((gc 0).mul (CC 0 1 k)).add ((gc 1).mul (CC 0 2 k))).add ((gc 2).mul (CC 1 2 k))
  simp only [actualNativeCovariantDirac,actualCovariantDiracJet,Finset.sum_apply]
  exact ContDiffOn.sum (fun i _=>actual_native_spin_clV_components_smooth Ω _ _
    (fun k=>F i k) (fun k=>(P i k).add (C i k)) r)

theorem actual_native_spin_current_smooth_compact
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z w : SpaceModel→Spin) (hz : ∀ a,ContDiffOn ℝ ∞ (fun y=>z y a) Ω)
    (hw : ∀ a,ContDiffOn ℝ ∞ (fun y=>w y a) Ω)
    (cw : ∀ a,HasCompactSupport (fun y=>w y a) ∧ tsupport (fun y=>w y a)⊆Ω)
    (i : Ix3) :
    ContDiff ℝ ∞ (actualNativeSpinGreenCurrent h z w i) ∧
      HasCompactSupport (actualNativeSpinGreenCurrent h z w i) := by
  let J := actualNativeSpinGreenCurrent h z w i
  let K := tsupport (fun y=>w y 0)∪tsupport (fun y=>w y 1)
  have cK : IsCompact K := (cw 0).1.union (cw 1).1
  have subK : K⊆Ω := union_subset (cw 0).2 (cw 1).2
  have zero (y : SpaceModel) (hy : y∉K) : J y=0 := by
    have W (a : Fin 2) : w y a=0 := by
      fin_cases a
      · exact image_eq_zero_of_notMem_tsupport (f:=fun t : SpaceModel=>w t 0) (x:=y) (fun m=>hy (Or.inl m))
      · exact image_eq_zero_of_notMem_tsupport (f:=fun t : SpaceModel=>w t 1) (x:=y) (fun m=>hy (Or.inr m))
    simp [J,actualNativeSpinGreenCurrent,show w y=0 from funext W,hRe]
  have support : tsupport J⊆K := closure_minimal (fun y hy=>by
    by_contra j
    exact hy (zero y j)) cK.isClosed
  refine ⟨contDiff_iff_contDiffAt.mpr fun x=>?_ ,cK.of_isClosed_subset (isClosed_tsupport J) support⟩
  by_cases hx : x∈Ω
  · obtain ⟨_,F⟩ := actual_native_spin_frames_smooth Ω h H sym pos
    have δ (y : SpaceModel) (hy : y∈Ω) : 0<(h y).det := by
      obtain ⟨G,T⟩ := actual_spin_coframe_gram_positive (h y) (sym y hy) (pos y hy)
      rw [←G,Matrix.det_mul,Matrix.det_transpose]
      exact mul_pos T T
    have d : ContDiffOn ℝ ∞ (actualHorizontalChartDensity h) Ω :=
      (actualMatrix_det_contDiffOn Ω h H).sqrt (fun y hy=>(δ y hy).ne')
    have T := actual_native_hRe_components_smooth Ω _ _
      (actual_native_spin_clV_components_smooth Ω _ z (fun a=>F i a) hz) hw
    exact (d.mul T).contDiffAt (O.mem_nhds hx)
  · have hxK : x∉K := fun h=>hx (subK h)
    have xb : ∀ᶠ y in 𝓝 x,y∉K := cK.isClosed.isOpen_compl.mem_nhds hxK
    exact (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (xb.mono zero)

#print axioms actual_native_Dirac_components_smooth
#print axioms actual_native_spin_current_smooth_compact
end
end EMClassification.Tod3.SpinClifford
