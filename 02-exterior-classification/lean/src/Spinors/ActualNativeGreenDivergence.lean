import integration_tod3.SpinActualNativeFrameDensityBalance
import integration_tod3.SpinActualNativeGreenJet

/-! Exact native pointwise Green equality, with the physical metric
density from the original Gauss/Dirac chart, acting on the original
spinor components. -/
namespace EMClassification.Tod3.SpinClifford
open Set Filter Tod4
open scoped Topology ContDiff BigOperators
noncomputable section

def actualNativeCovariantDirac (h : SpatialCov2) (q : SpaceModel→Spin)
    (x : SpaceModel) : Spin :=
  actualCovariantDiracJet (actualNativeSpinFrameRow h x) (actualNativeSpinFrameGamma h x)
    (q x) (fun i=>actualNativeSpinPartial i q x)

def actualNativeSpinGreenCurrent
    (h : SpatialCov2) (z w : SpaceModel→Spin) (i : Ix3) (x : SpaceModel) : ℝ :=
  actualHorizontalChartDensity h x * hRe (clV (actualNativeSpinFrameRow h x i) (z x)) (w x)

theorem actual_native_spin_Green_divergence
    (Ω : Set SpaceModel) (O : IsOpen Ω) (h : SpatialCov2) (x : SpaceModel) (hx : x∈Ω)
    (H : ∀ i j,ContDiffOn ℝ ∞ (fun y=>h y i j) Ω)
    (sym : ∀ y∈Ω,∀ i j,h y i j=h y j i)
    (pos : ∀ y∈Ω,∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (z w : SpaceModel→Spin) (hz : ∀ a,DifferentiableAt ℝ (fun y=>z y a) x)
    (hw : ∀ a,DifferentiableAt ℝ (fun y=>w y a) x) :
    (∑ i,normCutSpatialPartial (actualNativeSpinGreenCurrent h z w i) x i)=
      actualHorizontalChartDensity h x*(hRe (actualNativeCovariantDirac h z x) (w x)-
        hRe (z x) (actualNativeCovariantDirac h w x)) := by
  let ρ := actualHorizontalChartDensity h
  let c := fun i y=>actualNativeSpinFrameRow h y i
  let a := fun i=>actualNativeSpinFrameGamma h x i
  let V := fun i=>c i x
  let dV := actualNativeSpinFrameRowPartial h x
  let dρ := fun i=>normCutSpatialPartial ρ x i
  let dz := fun i=>actualNativeSpinPartial i z x
  let dw := fun i=>actualNativeSpinPartial i w x
  have nb : ∀ᶠ y in 𝓝 x,y∈Ω := O.mem_nhds hx
  obtain ⟨_,Fr⟩ := actual_native_spin_frames_smooth Ω h H sym pos
  have Vd (i k : Ix3) : DifferentiableAt ℝ (fun y=>c i y k) x :=
    ((Fr i k).contDiffAt nb).differentiableAt (by simp)
  have hd (i j : Ix3) : DifferentiableAt ℝ (fun y=>h y i j) x :=
    ((H i j).contDiffAt nb).differentiableAt (by simp)
  obtain ⟨G,T⟩ := actual_spin_coframe_gram_positive (h x) (sym x hx) (pos x hx)
  have determinant : 0<(h x).det := by
    rw [←G,Matrix.det_mul,Matrix.det_transpose]
    exact mul_pos T T
  have ρd : DifferentiableAt ℝ ρ x :=
    (actualHorizontal_density_chart_partial h x 0 determinant hd).1
  have Q (i : Ix3) : normCutSpatialPartial (actualNativeSpinGreenCurrent h z w i) x i=
      dρ i*hRe (clV (V i) (z x)) (w x)+
        ρ x*(hRe (clV (dV i) (z x)) (w x)+hRe (clV (V i) (dz i)) (w x)+
          hRe (clV (V i) (z x)) (dw i)) := by
    let p := fun y=>clV (c i y) (z y)
    obtain ⟨Pd,P⟩ := actual_native_spin_clifford_deriv (c i) z x i (Vd i) hz
    have aP : actualNativeSpinPartial i p x=clV (dV i) (z x)+clV (V i) (dz i) := P
    have cP : DifferentiableAt ℝ (fun y=>hRe (p y) (w y)) x :=
      actual_native_spin_hRe_differentiable p w x Pd hw
    have df := (ρd.hasFDerivAt.mul cP.hasFDerivAt).fderiv
    change fderiv ℝ (fun y=>ρ y*hRe (p y) (w y)) x=
      ρ x • fderiv ℝ (fun y=>hRe (p y) (w y)) x+hRe (p x) (w x) • fderiv ℝ ρ x at df
    unfold actualNativeSpinGreenCurrent normCutSpatialPartial
    change fderiv ℝ (fun y=>ρ y*hRe (p y) (w y)) x (endUnitAxis i)=_
    rw [df]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change ρ x*normCutSpatialPartial (fun y=>hRe (p y) (w y)) x i+
      hRe (p x) (w x)*dρ i=_
    rw [actual_native_spin_hRe_partial p w x i Pd hw,aP,actual_spin_pair_add_left]
    change ρ x*(hRe (clV (dV i) (z x)) (w x)+hRe (clV (V i) (dz i)) (w x)+
      hRe (clV (V i) (z x)) (dw i))+hRe (clV (V i) (z x)) (w x)*dρ i=_
    ring
  simp_rw [Q]
  exact actual_weighted_formal_Dirac_current (ρ x) dρ V dV a (z x) (w x) dz dw
    (actual_native_spin_frame_density_balance Ω O h x hx H sym pos)

#print axioms actual_native_spin_Green_divergence
end
end EMClassification.Tod3.SpinClifford
