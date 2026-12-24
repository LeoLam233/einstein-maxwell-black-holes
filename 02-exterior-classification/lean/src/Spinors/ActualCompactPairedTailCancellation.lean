import integration_tod3.SpinActualHeightCurrentRead
import integration_tod3.SpinActualEveryEndHeightBoundary
import integration_tod3.SpinActualMarkedPhysicalNormIntegral

/-! Compact tests have zero spin current beyond their actual marked
supports. The remaining true scalar current on every genuine end
is controlled by the original two regularizers, hence disappears
under the same physical height cutoff without a separate end flux
assumption for these compact tests. -/
namespace EMClassification.Tod3.SpinEnd
open Set Filter Function MeasureTheory SpinClifford SpinRegularization PairedGeometry RestHarmonic SwitchedFlux
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000

variable {M : Type*} [TopologicalSpace M] {A : ActualSpatialMetricAtlas M}

theorem actual_paired_physical_height_scalar_read_in_native_coordinates
    (v w t s : M→ℝ) (vs : restActualSpatialWrittenSmooth A v)
    (ws : restActualSpatialWrittenSmooth A w) (ts : restActualSpatialWrittenSmooth A t)
    (E Z : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x)) (x : M) :
    (actualPairedWrittenPhysicalSwitch v w t vs ws ts E Z sym tr).cutoffDerivativePairing s x=
      pairedNormalFlux ((v x)^2) ((w x)^2) (t x) (E.pairing s x) (Z.pairing s x) := by
  let e := A.chart x
  let y := e x
  let d := normCutSpatialPartial (s ∘ e.symm) y
  let P := fun i=>E.vector x y i
  let Q := fun i=>Z.vector x y i
  have xy := e.left_inv (A.memSource x)
  have r (J : RestActualSpatialDivergenceField A) :
      J.pairing s x=dot d (fun i=>J.vector x y i) := by
    unfold RestActualSpatialDivergenceField.pairing
    rw [actual_native_spin_dot_as_sum]
    change (fderiv ℝ (s ∘ e.symm) y) (J.vector x y)=∑ i,d i*J.vector x y i
    nth_rw 1 [←sum_smul_endUnitAxis (J.vector x y)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    exact mul_comm _ _
  rw [r E,r Z]
  change dot d (max ((v (e.symm y))^2-(w (e.symm y))^2)
      (t (e.symm y)*((v (e.symm y))^2+(w (e.symm y))^2)) • ((2:ℝ) • P)+
      (-((v (e.symm y))^2+(w (e.symm y))^2)) • Q)=_
  rw [xy]
  simp only [dot,pairedNormalFlux,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem actual_scalar_paired_small_tail_current_price
    (v₂ w₂ t e z C : ℝ) (vn : 0≤v₂) (wn : 0≤w₂)
    (t₀ : 0≤t) (t₁ : t≤1) (he : |e|≤C) (hz : |z|≤C) :
    |pairedNormalFlux v₂ w₂ t e z|≤(3*C)*(v₂+w₂) := by
  let W := v₂+w₂
  let b := max (v₂-w₂) (t*W)
  have W₀ : 0≤W := add_nonneg vn wn
  have A : v₂-w₂≤W := by unfold W; linarith only [wn]
  have B : t*W≤W := mul_le_of_le_one_left W₀ t₁
  have b₀ : 0≤b := (mul_nonneg t₀ W₀).trans (le_max_right _ _)
  have b₁ : b≤W := max_le A B
  have E : |2*b*e|≤2*(W*C) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) b₀),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul b₁ he (abs_nonneg _) W₀) (by norm_num)
  have Z : |W*z|≤W*C := by
    rw [abs_mul,abs_of_nonneg W₀]
    exact mul_le_mul_of_nonneg_left hz W₀
  change |2*b*e-W*z|≤3*C*W
  have F := (abs_sub _ _).trans (add_le_add E Z)
  exact F.trans_eq (by ring)

theorem actual_marked_compact_tests_have_real_endwise_zero_difference
    {I : Type*} [Fintype I] [ChartedSpace SpaceModel M]
    (D : ActualSpinEndHeightCover M I)
    (F G : ActualC30RMarkedSpinLift A) (τ υ t : M→ℝ)
    (ψ : ∀ x,F.PhysicalFiber x) (ζ : ∀ x,G.PhysicalFiber x)
    (Ψ : F.SmoothSection ψ) (Z : G.SmoothSection ζ)
    (ψK : IsCompact (F.sectionSupport ψ)) (ζK : IsCompact (G.sectionSupport ζ))
    (τS : ActualC30RMarkedSpinLift.SmoothRealScalar A τ) (τ₀ : ∀ x,0<τ x)
    (υS : ActualC30RMarkedSpinLift.SmoothRealScalar A υ) (υ₀ : ∀ x,0<υ x)
    (ts : restActualSpatialWrittenSmooth A t) (tR : ∀ x,0≤t x ∧ t x≤1)
    (E ZF : RestActualSpatialDivergenceField A)
    (sym : ∀ p y,y∈(A.chart p).target→(A.metric p y).transpose=A.metric p y)
    (tr : ∀ p q x,x∈(A.chart p).source∩(A.chart q).source→
      ContDiffAt ℝ 2 (A.transition p q) (A.chart p x))
    (smooth : ∀ j k,ContDiffOn ℝ ∞ (A.transition j k) (A.spinOverlap j k))
    (ε₁ ε₂ : ℝ)
    (τr : ∀ x,τ x=ε₁/(1+D.height x)^2) (υr : ∀ x,υ x=ε₂/(1+D.height x)^2)
    (endBound : ∀ i,∃ R C : ℝ,0≤C∧∀ x∈D.tail i,R≤D.depth i x→
      |E.pairing D.height x|≤C ∧ |ZF.pairing D.height x|≤C) :
    let v := F.markedPhysicalSpinRegularizer τ ψ
    let w := G.markedPhysicalSpinRegularizer υ ζ
    let J := F.markedSpinEnergyDivergenceField τ ψ τS τ₀ Ψ smooth sym
    let K := G.markedSpinEnergyDivergenceField υ ζ υS υ₀ Z smooth sym
    let W := actualPairedWrittenPhysicalSwitch v w t
      (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
      (G.actual_marked_positive_regularizer_written_smooth υ ζ υS υ₀ Z).1 ts E ZF sym tr
    ∀ i ε,0<ε→∃ R : ℝ,∀ x∈D.tail i,R≤D.depth i x→
      |actualPhysicalPairedCutoffBoundary W J K D.height x|≤ε := by
  intro v w J K W i ε e
  let S := F.sectionSupport ψ ∪ G.sectionSupport ζ
  have Sc : IsCompact S := ψK.union ζK
  obtain ⟨R₀,hR₀⟩ := (Sc.image D.height_smooth.continuous).bddAbove
  obtain ⟨R₁,C,C₀,H⟩ := endBound i
  let a := (3*C)*(ε₁+ε₂)
  let R := max 3 (max (R₀+1) (max R₁ (a/ε+1)))
  refine ⟨R,fun x hx hxR=>?_⟩
  let s := D.height x
  have h3 : 3≤D.depth i x := (le_max_left _ _).trans hxR
  have hs : D.height x=D.depth i x := by
    rw [D.height_on_end i hx,actual_spin_depth_profile_far _ (by linarith only [h3])]
  have h0 : R₀+1≤s := by
    change R₀+1≤D.height x
    rw [hs]
    exact (le_max_left _ _).trans ((le_max_right _ _).trans hxR)
  have h1 : R₁≤D.depth i x := (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans hxR))
  have h2 : a/ε+1≤s := by
    change a/ε+1≤D.height x
    rw [hs]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hxR))
  have off : x∉S := fun hx=>by
    have z := hR₀ (show D.height x∈D.height '' S from ⟨x,hx,rfl⟩)
    change s≤R₀ at z
    linarith only [h0,z]
  have foff : x∉F.sectionSupport ψ := fun hf=>off (Or.inl hf)
  have goff : x∉G.sectionSupport ζ := fun hg=>off (Or.inr hg)
  have j0 : J.pairing D.height x=0 := by
    unfold RestActualSpatialDivergenceField.pairing
    change (fderiv ℝ (D.height ∘ (A.chart x).symm) (A.chart x x)) (F.markedSpinEnergyVector τ ψ x (A.chart x x))=0
    rw [F.actual_markedEnergyVector_zero_off_physical_spin_support τ ψ Ψ (A.memSource x) foff,map_zero]
  have k0 : K.pairing D.height x=0 := by
    unfold RestActualSpatialDivergenceField.pairing
    change (fderiv ℝ (D.height ∘ (A.chart x).symm) (A.chart x x)) (G.markedSpinEnergyVector υ ζ x (A.chart x x))=0
    rw [G.actual_markedEnergyVector_zero_off_physical_spin_support υ ζ Z (A.memSource x) goff,map_zero]
  have ψ0 : ψ x=F.realZero x := not_ne_iff.mp (fun ne=>foff (subset_closure ne))
  have ζ0 : ζ x=G.realZero x := not_ne_iff.mp (fun ne=>goff (subset_closure ne))
  have v2 : (v x)^2=τ x := by
    unfold v ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    rw [ψ0,F.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (τ₀ x).le]
  have w2 : (w x)^2=υ x := by
    unfold w ActualC30RMarkedSpinLift.markedPhysicalSpinRegularizer
    rw [ζ0,G.squaredNorm_realZero,source_f_square,zero_add,Real.sqrt_sq (υ₀ x).le]
  have rr := actual_paired_physical_height_scalar_read_in_native_coordinates v w t D.height
    (F.actual_marked_positive_regularizer_written_smooth τ ψ τS τ₀ Ψ).1
    (G.actual_marked_positive_regularizer_written_smooth υ ζ υS υ₀ Z).1 ts E ZF sym tr x
  change W.cutoffDerivativePairing D.height x=
    pairedNormalFlux ((v x)^2) ((w x)^2) (t x) (E.pairing D.height x) (ZF.pairing D.height x) at rr
  unfold actualPhysicalPairedCutoffBoundary
  rw [j0,k0,add_zero,sub_zero,rr,v2,w2]
  have Hx := H x hx h1
  refine (actual_scalar_paired_small_tail_current_price _ _ _ _ _ C (τ₀ x).le (υ₀ x).le
    (tR x).1 (tR x).2 Hx.1 Hx.2).trans ?_
  rw [τr,υr,←add_div,←mul_div_assoc]
  change a/(1+s)^2≤ε
  have S₀ := D.height_nonnegative x
  change 0≤s at S₀
  have Spos : 0<1+s := by linarith only [S₀]
  have hsmall : a/ε≤(1+s)^2 := by nlinarith only [h2,S₀,sq_nonneg s]
  exact (div_le_iff₀ (sq_pos_of_pos Spos)).mpr ((div_le_iff₀ e).mp hsmall |>.trans_eq (mul_comm _ _))

#print axioms actual_paired_physical_height_scalar_read_in_native_coordinates
#print axioms actual_scalar_paired_small_tail_current_price
#print axioms actual_marked_compact_tests_have_real_endwise_zero_difference
end
end EMClassification.Tod3.SpinEnd