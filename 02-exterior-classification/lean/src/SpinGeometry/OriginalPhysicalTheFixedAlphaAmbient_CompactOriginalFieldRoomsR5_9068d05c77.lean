import C30RSeatSpin.OriginalPhysicalTheSameFourAxisAmbientWordErrorsPayItsTrueTwoFrechetJetsOnThePhysicalCompactRoom
import TOD2_NORM_ACTUAL_ORDINARY_SECOND_PRODUCT_R2
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! Price the literal ambient metric pullback on the same compact
physical annulus. The true fixed angle change supplies its own
Jacobian derivatives, and the only variable inputs are the
unrelabeled original ambient component jets in its receiving room. -/
namespace EMClassification.Tod3.C30RSeatFlux
open Set Filter Function Matrix ContinuousLinearMap Tod4 WedgeEdge StationaryRicci ChartCovariance
open scoped Topology Manifold ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel

private theorem smooth_comp_first_two_frechet_norms_from_the_same_actual_written_input_jets
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (p : E→F) (g : F→G) (U : Set E) (V : Set F) (Uo : IsOpen U) (Vo : IsOpen V)
    (ps : ContDiffOn ℝ ∞ p U) (gs : ContDiffOn ℝ ∞ g V) (pv : MapsTo p U V)
    (x : E) (hx : x∈U) (A B : ℝ) (Ap : 0≤A) (Bp : 0≤B)
    (p₁ : ‖fderiv ℝ p x‖≤A) (p₂ : ‖fderiv ℝ (fderiv ℝ p) x‖≤A)
    (g₁ : ‖fderiv ℝ g (p x)‖≤B) (g₂ : ‖fderiv ℝ (fderiv ℝ g) (p x)‖≤B) :
    ‖fderiv ℝ (g∘p) x‖≤B*A ∧
      ‖fderiv ℝ (fderiv ℝ (g∘p)) x‖≤B*A^2+B*A := by
  have pd (y : E) (hy : y∈U) : DifferentiableAt ℝ p y :=
    (ps.contDiffAt (Uo.mem_nhds hy)).differentiableAt (by simp)
  have gd (y : F) (hy : y∈V) : DifferentiableAt ℝ g y :=
    (gs.contDiffAt (Vo.mem_nhds hy)).differentiableAt (by simp)
  have yield₁ (y : E) (hy : y∈U) :
      fderiv ℝ (g∘p) y=(fderiv ℝ g (p y)).comp (fderiv ℝ p y) :=
    ((gd _ (pv hy)).hasFDerivAt.comp y (pd _ hy).hasFDerivAt).fderiv
  refine ⟨?_,?_⟩
  · rw [yield₁ x hx]
    exact ((fderiv ℝ g (p x)).opNorm_comp_le (fderiv ℝ p x)).trans
      (mul_le_mul g₁ p₁ (norm_nonneg _) Bp)
  let Cp := fderiv ℝ p x
  let Cg := fderiv ℝ g (p x)
  let Hp := fderiv ℝ (fderiv ℝ p) x
  let Hg := fderiv ℝ (fderiv ℝ g) (p x)
  have gs' : ContDiffOn ℝ ∞ (fderiv ℝ g) V := gs.fderiv_of_isOpen Vo (by simp)
  have ps' : ContDiffOn ℝ ∞ (fderiv ℝ p) U := ps.fderiv_of_isOpen Uo (by simp)
  have C₀ : HasFDerivAt (fderiv ℝ g ∘ p) (Hg.comp Cp) x := by
    have G : DifferentiableAt ℝ (fderiv ℝ g) (p x) :=
      (gs'.contDiffAt (Vo.mem_nhds (pv hx))).differentiableAt (by simp)
    exact G.hasFDerivAt.comp x (pd x hx).hasFDerivAt
  have C₁ : HasFDerivAt (fderiv ℝ p) Hp x :=
    ((ps'.contDiffAt (Uo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have eqG : fderiv ℝ (g∘p)=ᶠ[𝓝 x] fun y=>(fderiv ℝ g (p y)).comp (fderiv ℝ p y) :=
    (Uo.eventually_mem hx).mono yield₁
  have read (v : E) :
      fderiv ℝ (fderiv ℝ (g∘p)) x v=(Hg (Cp v)).comp Cp+Cg.comp (Hp v) := by
    have cp := C₀.clm_comp C₁
    change HasFDerivAt (fun y : E => (fderiv ℝ g (p y)).comp (fderiv ℝ p y)) _ x at cp
    rw [eqG.fderiv_eq, cp.fderiv]
    change Cg.comp (Hp v)+(Hg (Cp v)).comp Cp=(Hg (Cp v)).comp Cp+Cg.comp (Hp v)
    exact add_comm _ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have A₁ : ‖Cp v‖≤ A*‖v‖ :=
    (Cp.le_opNorm v).trans (mul_le_mul_of_nonneg_right p₁ (norm_nonneg _))
  have A₂ : ‖Hp v‖≤ A*‖v‖ :=
    (Hp.le_opNorm v).trans (mul_le_mul_of_nonneg_right p₂ (norm_nonneg _))
  have B₂ : ‖Hg (Cp v)‖≤ B*(A*‖v‖) :=
    (Hg.le_opNorm (Cp v)).trans (mul_le_mul g₂ A₁ (norm_nonneg _) Bp)
  have pA : ‖(Hg (Cp v)).comp Cp‖≤(B*A^2)*‖v‖ := by
    calc
      _≤‖Hg (Cp v)‖*‖Cp‖ := (Hg (Cp v)).opNorm_comp_le Cp
      _≤(B*(A*‖v‖))*A := mul_le_mul B₂ p₁ (norm_nonneg _) (by positivity)
      _=_ := by ring
  have pB : ‖Cg.comp (Hp v)‖≤(B*A)*‖v‖ := by
    calc
      _≤‖Cg‖*‖Hp v‖ := Cg.opNorm_comp_le (Hp v)
      _≤B*(A*‖v‖) := mul_le_mul g₁ A₂ (norm_nonneg _) Bp
      _=_ := by ring
  rw [read]
  exact (norm_add_le _ _).trans ((add_le_add pA pB).trans_eq (by ring))

private theorem compactPositiveNormBound {Z : Type*} [NormedAddCommGroup Z]
    (K : Set X) (Kc : IsCompact K) (j : X→Z) (c : ContinuousOn j K) :
    ∃B≥0,∀x∈K,‖j x‖≤B := by
  have h : ContinuousOn (fun x=>‖j x‖) K := c.norm
  obtain ⟨B,hB⟩ := (Kc.image_of_continuousOn h).bddAbove
  exact ⟨max 0 B,le_max_left _ _,fun x hx=>
    (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩

private theorem compactFixedMapPrice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (K O : Set X) (Kc : IsCompact K) (Oo : IsOpen O) (sub : K⊆O)
    (f : X→F) (fs : ContDiffOn ℝ ∞ f O) :
    ∃ B≥0,∀x∈K,‖f x‖≤B ∧ ‖fderiv ℝ f x‖≤B ∧ ‖fderiv ℝ (fderiv ℝ f) x‖≤B := by
  have d₁ : ContDiffOn ℝ ∞ (fderiv ℝ f) O := fs.fderiv_of_isOpen Oo (by simp)
  have d₂ : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) O := d₁.fderiv_of_isOpen Oo (by simp)
  obtain ⟨B₀,b₀,p₀⟩ := compactPositiveNormBound K Kc f (fs.continuousOn.mono sub)
  obtain ⟨B₁,b₁,p₁⟩ := compactPositiveNormBound K Kc (fderiv ℝ f) (d₁.continuousOn.mono sub)
  obtain ⟨B₂,b₂,p₂⟩ := compactPositiveNormBound K Kc (fderiv ℝ (fderiv ℝ f)) (d₂.continuousOn.mono sub)
  refine ⟨B₀+B₁+B₂,add_nonneg (add_nonneg b₀ b₁) b₂,fun x hx=>⟨?_,?_,?_⟩⟩
  · exact (p₀ x hx).trans
      ((le_add_of_nonneg_right b₁).trans (le_add_of_nonneg_right b₂))
  · exact (p₁ x hx).trans
      ((le_add_of_nonneg_left b₀).trans (le_add_of_nonneg_right b₂))
  · exact (p₂ x hx).trans (le_add_of_nonneg_left (add_nonneg b₀ b₁))

private structure FourSlotJet (f : X→ℝ) (x : X) (B : ℝ) : Prop where
  reg : ContDiffAt ℝ 2 f x
  nonneg : 0≤B
  value : |f x|≤B
  first : ∀i,|normActualOrdinaryPartial f (eAxis i) x|≤B
  second : ∀i j,|normActualOrdinaryPartial (normActualOrdinaryPartial f (eAxis j)) (eAxis i) x|≤B

private theorem FourSlotJet.ofFrechet (f : X→ℝ) (x : X) (B R : ℝ) (Bn : 0≤B) (Rn : 0≤R)
    (axes : ∀i : Ix4,‖eAxis i‖≤R) (fs : ContDiffAt ℝ ∞ f x)
    (a : |f x|≤B) (b : ‖fderiv ℝ f x‖≤B) (c : ‖fderiv ℝ (fderiv ℝ f) x‖≤B) :
    FourSlotJet f x (B*(1+R+R^2)) := by
  refine ⟨fs.of_le (by simp),by positivity,a.trans ?_,?_,?_⟩
  · nlinarith only [Bn,mul_nonneg Bn Rn,mul_nonneg Bn (sq_nonneg R)]
  · intro i
    change |fderiv ℝ f x (eAxis i)|≤_
    rw [←Real.norm_eq_abs]
    have h : ‖(fderiv ℝ f x) (eAxis i)‖≤B*R :=
      ((fderiv ℝ f x).le_opNorm (eAxis i)).trans (mul_le_mul b (axes i) (norm_nonneg _) Bn)
    exact h.trans (by nlinarith only [Bn,mul_nonneg Bn (sq_nonneg R)])
  · intro i j
    have d : DifferentiableAt ℝ (fderiv ℝ f) x :=
      ((fs.fderiv_right (m:=1) (by simp))).differentiableAt (by simp)
    change |gncActualOrdinaryWord [i,j] f x|≤_
    rw [the_actual_ordinary_two_words_are_the_same_written_second_derivative_evaluated_on_its_original_axes f x d i j,
      ←Real.norm_eq_abs]
    let L := fderiv ℝ (fderiv ℝ f) x
    have C₁ : ‖L (eAxis i)‖≤B*R :=
      (L.le_opNorm _).trans (mul_le_mul c (axes i) (norm_nonneg _) Bn)
    calc
      _≤‖L (eAxis i)‖*‖eAxis j‖ := (L (eAxis i)).le_opNorm _
      _≤(B*R)*R := mul_le_mul C₁ (axes j) (norm_nonneg _) (mul_nonneg Bn Rn)
      _≤B*(1+R+R^2) := by nlinarith only [Bn,mul_nonneg Bn Rn]

private theorem FourSlotJet.add {f g : X→ℝ} {x : X} {A B : ℝ}
    (F : FourSlotJet f x A) (G : FourSlotJet g x B) :
    FourSlotJet (fun y=>f y+g y) x (A+B) := by
  refine ⟨F.reg.add G.reg,add_nonneg F.nonneg G.nonneg,
    (abs_add_le _ _).trans (add_le_add F.value G.value),?_,?_⟩
  · intro i
    rw [norm_actual_ordinary_partial_add _ _ x _ (F.reg.differentiableAt (by decide)) (G.reg.differentiableAt (by decide))]
    exact (abs_add_le _ _).trans (add_le_add (F.first i) (G.first i))
  · intro i j
    let P := @normActualOrdinaryPartial X _ _
    let u := eAxis j
    let w := eAxis i
    have germ : P (fun y=>f y+g y) u=ᶠ[𝓝 x] fun y=>P f u y+P g u y := by
      filter_upwards [F.reg.eventually (by decide),G.reg.eventually (by decide)] with y f₀ g₀
      exact norm_actual_ordinary_partial_add f g y u (f₀.differentiableAt (by decide)) (g₀.differentiableAt (by decide))
    change |fderiv ℝ (P (fun y=>f y+g y) u) x w|≤_
    rw [germ.fderiv_eq]
    have hh := norm_actual_ordinary_partial_add (P f u) (P g u) x w
      (norm_actual_ordinary_partial_C1 f x u F.reg) (norm_actual_ordinary_partial_C1 g x u G.reg)
    change fderiv ℝ (fun y=>P f u y+P g u y) x w=P (P f u) w x+P (P g u) w x at hh
    rw [hh]
    exact (abs_add_le _ _).trans (add_le_add (F.second i j) (G.second i j))

private theorem FourSlotJet.mul {f g : X→ℝ} {x : X} {A B : ℝ}
    (F : FourSlotJet f x A) (G : FourSlotJet g x B) :
    FourSlotJet (fun y=>f y*g y) x (4*A*B) := by
  have AB := mul_nonneg F.nonneg G.nonneg
  refine ⟨F.reg.mul G.reg,mul_nonneg (mul_nonneg (by norm_num) F.nonneg) G.nonneg,?_,?_,?_⟩
  · rw [abs_mul]
    have r := mul_le_mul F.value G.value (abs_nonneg _) F.nonneg
    nlinarith only [r,AB]
  · intro i
    rw [norm_actual_ordinary_partial_mul _ _ x _ (F.reg.differentiableAt (by decide)) (G.reg.differentiableAt (by decide))]
    have f₁ : |normActualOrdinaryPartial f (eAxis i) x*g x|≤A*B := by
      rw [abs_mul];exact mul_le_mul (F.first i) G.value (abs_nonneg _) F.nonneg
    have g₁ : |f x*normActualOrdinaryPartial g (eAxis i) x|≤A*B := by
      rw [abs_mul];exact mul_le_mul F.value (G.first i) (abs_nonneg _) F.nonneg
    have t := (abs_add_le _ _).trans (add_le_add f₁ g₁)
    nlinarith only [t,AB]
  · intro i j
    simpa only [mul_one] using norm_actual_ordinary_second_product_uniform_price
      f g x (eAxis j) (eAxis i) F.reg G.reg A B 1 1 F.nonneg G.nonneg
      zero_le_one zero_le_one (by norm_num) F.value G.value
      (by simpa using F.first j) (by simpa using F.first i) (by simpa using G.first j) (by simpa using G.first i)
      (by simpa using F.second i j) (by simpa using G.second i j)

private theorem FourSlotJet.sum {I : Type*} (s : Finset I) (f : I→X→ℝ)
    (x : X) (B : I→ℝ) (p : ∀i∈s,FourSlotJet (f i) x (B i)) :
    FourSlotJet (fun y=>∑i∈s,f i y) x (∑i∈s,B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contDiffAt_const,le_rfl,by simp,?_,?_⟩
    · intro i; simp [normActualOrdinaryPartial]
    · intro i j
      have Z : normActualOrdinaryPartial (fun _ : X=>(0:ℝ)) (eAxis j)=(fun _ : X=>0) := by
        funext y
        simp [normActualOrdinaryPartial]
      change |normActualOrdinaryPartial (normActualOrdinaryPartial (fun _ : X=>(0:ℝ)) (eAxis j)) (eAxis i) x|≤0
      rw [Z]
      simp [normActualOrdinaryPartial]
  | @insert a s h ih =>
    simp only [Finset.sum_insert h]
    exact (p a (Finset.mem_insert_self _ _)).add (ih fun i hi=>p i (Finset.mem_insert_of_mem hi))

set_option maxHeartbeats 5000000 in
theorem the_same_fixed_native_phase_rechart_carries_uniform_true_two_jet_prices_into_the_actual_pulled_ambient_matrix
    {I : Type*} (K O : Set X) (Kc : IsCompact K) (Oo : IsOpen O) (sub : K⊆O)
    (f : X→X) (fs : ContDiffOn ℝ ∞ f O)
    (g : I→Cov2) (V : I→Set X) (Vo : ∀n,IsOpen (V n)) (visit : ∀n,MapsTo f K (V n))
    (gs : ∀n i j,ContDiffOn ℝ ∞ (fun z=>g n z i j) (V n))
    (B : ℝ) (Bn : 0≤B) (price : ∀n,∀x∈K,∀i j,
      let u:=fun z=>g n z i j
      |u (f x)|≤B ∧ ‖fderiv ℝ u (f x)‖≤B ∧ ‖fderiv ℝ (fderiv ℝ u) (f x)‖≤B) :
    ∃L≥0,∀n,∃ W : Set X,IsOpen W ∧ K⊆W ∧ W⊆O ∧
      (∀i j,ContDiffOn ℝ ∞ (fun z=>actualCoordinatePull f (g n) z i j) W) ∧
      ∀x∈K,∀i j,let u:=fun z=>actualCoordinatePull f (g n) z i j
        |u x|≤L ∧ ‖fderiv ℝ u x‖≤L ∧ ‖fderiv ℝ (fderiv ℝ u) x‖≤L := by
  classical
  let J := actualChartJacobian f
  have js (a i : Ix4) : ContDiffOn ℝ ∞ (fun z=>J z a i) O :=
    actual_chartJacobian_smoothOn f O Oo fs a i
  obtain ⟨M,Mn,fprice⟩ := compactFixedMapPrice K O Kc Oo sub f fs
  have ex (a i : Ix4) := compactFixedMapPrice K O Kc Oo sub (fun z=>J z a i) (js a i)
  choose Jb Jn Jp using ex
  let N := ∑a : Ix4,∑i : Ix4,Jb a i
  have Nn : 0≤N := Finset.sum_nonneg fun a _=>Finset.sum_nonneg fun i _=>Jn a i
  have mix (a i : Ix4) : Jb a i≤N :=
    (Finset.single_le_sum (f:=Jb a) (fun i _=>Jn a i) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun a : Ix4=>∑i : Ix4,Jb a i)
        (fun a _=>Finset.sum_nonneg fun i _=>Jn a i) (Finset.mem_univ a))
  let R := 1+∑i : Ix4,‖eAxis i‖
  have Rn : 0≤R := by dsimp only [R];positivity
  have axes (i : Ix4) : ‖eAxis i‖≤R :=
    (Finset.single_le_sum (f:=fun i : Ix4=>‖eAxis i‖) (fun _ _=>norm_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let U := 1+R+R^2
  let A := N*U
  let C := B*(1+M+M^2)
  let D := C*U
  let S := 4*(4*A*D)*A
  refine ⟨16*(16*S),by dsimp only [S,A,D,C,U];positivity,?_⟩
  intro n
  let W := O ∩ f ⁻¹' V n
  have Wo : IsOpen W := fs.continuousOn.isOpen_inter_preimage Oo (Vo n)
  have WK : K⊆W := fun x hx=>⟨sub hx,visit n hx⟩
  have fW : ContDiffOn ℝ ∞ f W := fs.mono inter_subset_left
  have fV : MapsTo f W (V n) := fun _ hx=>hx.2
  have ps := actual_coordinatePull_smoothOn (g n) f W (V n) Wo fW fV (gs n)
  refine ⟨W,Wo,WK,inter_subset_left,ps,?_⟩
  intro x hx i j
  have Jprice (a i : Ix4) : FourSlotJet (fun z=>J z a i) x A :=
    FourSlotJet.ofFrechet _ _ N R Nn Rn axes ((js a i).contDiffAt (Oo.mem_nhds (sub hx)))
      ((Jp a i x hx).1.trans (mix a i)) ((Jp a i x hx).2.1.trans (mix a i)) ((Jp a i x hx).2.2.trans (mix a i))
  have gprice (a b : Ix4) : FourSlotJet ((fun z=>g n z a b) ∘ f) x D := by
    let g₀ := fun z=>g n z a b
    obtain ⟨val,d₁,d₂⟩ := price n x hx a b
    obtain ⟨b₁,b₂⟩ := smooth_comp_first_two_frechet_norms_from_the_same_actual_written_input_jets
      f g₀ W (V n) Wo (Vo n) fW (gs n a b) fV x (WK hx) M B Mn Bn
      (fprice x hx).2.1 (fprice x hx).2.2 d₁ d₂
    have BC : B≤C := by dsimp only [C];nlinarith only [mul_nonneg Bn Mn,mul_nonneg Bn (sq_nonneg M)]
    have dC : B*M≤C := by dsimp only [C];nlinarith only [Bn,mul_nonneg Bn (sq_nonneg M)]
    have d₂C : B*M^2+B*M≤C := by dsimp only [C];nlinarith only [Bn]
    exact FourSlotJet.ofFrechet _ _ C R (by dsimp only [C];positivity) Rn axes
      (((gs n a b).comp fW fV).contDiffAt (Wo.mem_nhds (WK hx)))
      (val.trans BC) (b₁.trans dC) (b₂.trans d₂C)
  have slots (a b : Ix4) : FourSlotJet (fun z=>J z a i*g n (f z) a b*J z b j) x S :=
    ((Jprice a i).mul (gprice a b)).mul (Jprice b j)
  have mPrice := FourSlotJet.sum Finset.univ
    (fun b : Ix4=>fun z=>∑a : Ix4,J z a i*g n (f z) a b*J z b j) x
    (fun _=>∑_a : Ix4,S)
    (fun b _=>FourSlotJet.sum Finset.univ (fun a : Ix4=>fun z=>J z a i*g n (f z) a b*J z b j)
      x (fun _=>S) (fun a _=>slots a b))
  have qEq : (fun z=>actualCoordinatePull f (g n) z i j)=
      (fun z=>∑b : Ix4,∑a : Ix4,J z a i*g n (f z) a b*J z b j) := by
    funext z
    unfold actualCoordinatePull
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
    rfl
  have P : FourSlotJet (fun z=>actualCoordinatePull f (g n) z i j) x (16*S) := by
    rw [qEq]
    convert mPrice using 1 <;> simp [Finset.sum_const,nsmul_eq_mul,Fintype.card_fin] <;> ring
  let u := fun z=>actualCoordinatePull f (g n) z i j
  have su : ContDiffAt ℝ ∞ u x := (ps i j).contDiffAt (Wo.mem_nhds (WK hx))
  have diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (su.fderiv_right (m:=1) (by simp)).differentiableAt (by simp)
  exact the_actual_same_native_word_zeroth_first_and_second_prices_bound_the_true_two_frechet_jets
    u x diff (16*S) P.nonneg P.value P.first P.second

#print axioms the_same_fixed_native_phase_rechart_carries_uniform_true_two_jet_prices_into_the_actual_pulled_ambient_matrix
end
end EMClassification.Tod3.C30RSeatFlux
