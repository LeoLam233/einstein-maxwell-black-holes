import C30RTod6OneCompactOriginalTimelikeConormalChamberPaysAllFiniteMixedDerivativesOfTheTrueNonstationaryFluxesAndTheirTimeSourceForEveryPhysicalMetricInOneScaleFamily
namespace EMClassification.Tod4
open Set Filter Function Metric ContinuousLinearMap Matrix
open Tod3.ChartCovariance Tod3.SpinWeak Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "V" => SpaceModel
local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ
local notation "J" => ActualGraphFullJet
local notation "X" => Tod5PhysicalMatrixAndGraphSlope × Mat
private theorem oneMetricNormMK (k:ℕ)(G:E→Mat)(x:E)(sm:ContDiffAt ℝ ∞ G x)(B:ℝ)(bp:0≤B)
    (bounds:∀i j:Ix4,‖iteratedFDeriv ℝ k (fun z=>G z i j) x‖≤B):
    ‖iteratedFDeriv ℝ k G x‖≤B:=by
  let row(i:Ix4):Mat→L[ℝ](Ix4→ℝ):=ContinuousLinearMap.proj i
  let col(j:Ix4):(Ix4→ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.proj j
  apply (iteratedFDeriv ℝ k G x).opNorm_le_bound bp
  intro v
  apply (Matrix.norm_le_iff (mul_nonneg bp (Finset.prod_nonneg (fun i _=>norm_nonneg (v i))))).2
  intro i j
  have rd:=((col j).comp (row i)).iteratedFDeriv_comp_left sm (by simp : (k:ℕ∞ω)≤∞)
  have same:=congrArg (fun T:ContinuousMultilinearMap ℝ (fun _:Fin k=>E) ℝ=>T v) rd
  change iteratedFDeriv ℝ k (fun z=>G z i j) x v=iteratedFDeriv ℝ k G x v i j at same
  rw [←same]
  exact (iteratedFDeriv ℝ k (fun z=>G z i j) x).le_of_opNorm_le (bounds i j) v

private theorem multilinearPairMK {A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A]
    [NormedAddCommGroup B][NormedSpace ℝ B][NormedAddCommGroup D][NormedSpace ℝ D]{k:ℕ}
    (f:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) B)(g:ContinuousMultilinearMap ℝ (fun _:Fin k=>A) D):
    ‖f.prod g‖≤‖f‖+‖g‖:=by
  apply (f.prod g).opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  change max ‖f v‖ ‖g v‖≤(‖f‖+‖g‖)*∏a,‖v a‖
  have p:0≤∏a,‖v a‖:=Finset.prod_nonneg (fun _ _=>norm_nonneg _)
  exact max_le ((f.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg g)) p))
    ((g.le_opNorm v).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg f)) p))

private theorem fixedCompactDerivativePricesMK {Z Y:Type*}[NormedAddCommGroup Z][NormedSpace ℝ Z][NormedAddCommGroup Y][NormedSpace ℝ Y]
    (g:Z→Y)(U K:Set Z)(o:IsOpen U)(kc:IsCompact K)(sub:K⊆U)(sm:ContDiffOn ℝ ∞ g U)(n:ℕ):
    ∃b≥1,∀i:ℕ,i≤n→∀x∈K,‖iteratedFDeriv ℝ i g x‖≤b:=by
  have ex(i:Fin (n+1)):∃C≥0,∀x∈K,‖iteratedFDeriv ℝ i.val g x‖≤C:=by
    have cc:=((ContinuousOn.continuousOn_iteratedFDeriv sm o (by simp : (i.val:ℕ∞ω)≤∞)).norm).mono sub
    obtain ⟨C,bd⟩:=kc.bddAbove_image cc
    exact ⟨max C 0,le_max_right _ _,fun x hx=>(bd (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
  choose C Cp pay using ex
  refine ⟨1+∑i,C i,le_add_of_nonneg_right (Finset.sum_nonneg (fun i _=>Cp i)),?_⟩
  intro j hj x hx
  let i:Fin (n+1):=⟨j,Nat.lt_succ_of_le hj⟩
  exact (pay i x hx).trans ((Finset.single_le_sum (fun k _=>Cp k) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))


private theorem sameMetricReadOnTheEventMK
    {A B D:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][NormedAddCommGroup B][NormedSpace ℝ B]
    [NormedAddCommGroup D][NormedSpace ℝ D]{ι:Type*}
    (t:A→B)(g:ι→B→D)(U L:Set A)(O:Set B)(uo:IsOpen U)(oo:IsOpen O)(lc:IsCompact L)(lu:L⊆U)
    (ts:ContDiffOn ℝ ∞ t U)(toO:MapsTo t U O)(gs:∀e,ContDiffOn ℝ ∞ (g e) O)
    (K:ι→Set A)(kl:∀e,K e⊆L)(n:ℕ)
    (p:∀j:ℕ,j≤n→∃C≥0,∀e q,q∈K e→‖iteratedFDeriv ℝ j (g e) (t q)‖≤C):
    ∃B₀≥0,∀e q,q∈K e→‖iteratedFDeriv ℝ n (g e∘t) q‖≤B₀:=by
  obtain ⟨D₀,D₁,pay⟩:=fixedCompactDerivativePricesMK t U L uo lc lu ts n
  choose C Cp pb using (fun j:Fin (n+1)=>p j.val (Nat.lt_succ_iff.mp j.isLt))
  let B₁:=∑j,C j
  have pos:0≤B₁:=Finset.sum_nonneg (fun j _=>Cp j)
  refine ⟨(n.factorial:ℝ)*B₁*D₀^n,by positivity,?_⟩
  intro e x hx
  have xl:=kl e hx
  have xu:=lu xl
  have sx:ContDiffOn ℝ ∞ (g e∘t) U:=(gs e).comp ts toO
  rw [←iteratedFDerivWithin_eq_iteratedFDeriv uo.uniqueDiffOn ((sx.contDiffAt (uo.mem_nhds xu)).of_le (by simp)) xu]
  apply norm_iteratedFDerivWithin_comp_le (gs e) ts (by simp) oo.uniqueDiffOn uo.uniqueDiffOn toO xu
  · intro j jn
    rw [iteratedFDerivWithin_eq_iteratedFDeriv oo.uniqueDiffOn (((gs e).contDiffAt (oo.mem_nhds (toO xu))).of_le (by simp)) (toO xu)]
    let a:Fin (n+1):=⟨j,Nat.lt_succ_of_le jn⟩
    exact (pb a e x hx).trans (Finset.single_le_sum (fun a _=>Cp a) (Finset.mem_univ a))
  · intro j jp jn
    rw [iteratedFDerivWithin_eq_iteratedFDeriv uo.uniqueDiffOn ((ts.contDiffAt (uo.mem_nhds xu)).of_le (by simp)) xu]
    exact (pay j jn x xl).trans (by simpa only [pow_one] using (pow_le_pow_right₀ D₁ jp))

/-- No ε derivatives are taken. Bounds for the sixteen scalar metric readers
give the time derivative, slope and true current/source on the actual full
jet. The only compact data are the finite coordinate window and the
positive-pressure matrix range visited by the tested jets. -/
theorem c30rTod6_the_sixteen_actual_written_metric_entries_pay_the_full_nonlinear_four_current_and_source_in_every_finite_jet_on_their_own_material_pressure_chamber
    {ι:Type*}(G:ι→Cov2)(O:Set E)(oo:IsOpen O)(S:Set Tod5PhysicalMatrixAndGraphSlope)(T:Set Mat)
    (sc:IsCompact S)(tc:IsCompact T)(regular:S⊆c30rTod5PhysicalSlopeCurrentRoom)
    (sm:∀e,ContDiffOn ℝ ∞ (G e) O)
    (U₀:Set J)(vo:IsOpen U₀)(evO:MapsTo actualGraphNativeFullJetEvent U₀ O)
    (L:Set J)(lc:IsCompact L)(lv:L⊆U₀)(K U:ι→Set J)(o:∀e,IsOpen (U e))(ku:∀e,K e⊆U e)
    (uv:∀e,U e⊆U₀)(kl:∀e,K e⊆L)
    (pos:∀e j,j∈U e→((G e) (actualGraphNativeFullJetEvent j),j.2.2)∈c30rTod5PhysicalSlopeCurrentRoom)
    (inside:∀e,MapsTo (c30rTod6ActualMaterialMetricSlopeTimeJet (G e)) (K e) (S×ˢT))
    (metric:∀k:ℕ,∀i j:Ix4,∃b≥0,∀e z,z∈K e→‖iteratedFDeriv ℝ k
      (fun t=>G e t i j) (actualGraphNativeFullJetEvent z)‖≤b):
    ∀k:ℕ,∃C≥0,∀e z,z∈K e→
       (∀i:Ix4,‖iteratedFDeriv ℝ k (actualGraphVerticalFrozenJetFlux (G e) i) z‖≤C) ∧
       ‖iteratedFDeriv ℝ k (actualGraphVerticalOriginalLowerSource (G e)) z‖≤C:=by
  classical
  let t:=c30rTod5FullPhysicalEventCLM
  let p:=c30rTod5FullPhysicalSlopeCLM
  let T₀(e:ι)(z:E):=fderiv ℝ (G e) z (eAxis 0)
  have hs(e:ι):ContDiffOn ℝ ∞ (T₀ e) O:=((sm e).fderiv_of_isOpen oo (m:=∞) (by simp)).clm_apply contDiffOn_const
  have Gs(e:ι):ContDiffOn ℝ ∞ (G e∘t) U₀:=(sm e).comp t.contDiff.contDiffOn evO
  have Ts(e:ι):ContDiffOn ℝ ∞ (T₀ e∘t) U₀:=(hs e).comp t.contDiff.contDiffOn evO
  have allMetric(k:ℕ):∃b≥0,∀e z,z∈K e→‖iteratedFDeriv ℝ k (G e) (t z)‖≤b:=by
    choose c cp paid using metric k
    let b:=∑i,∑j,c i j
    have bp:0≤b:=Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>cp i j))
    refine ⟨b,bp,?_⟩
    intro e z hz
    apply oneMetricNormMK k (G e) (t z) ((sm e).contDiffAt (oo.mem_nhds (evO (lv (kl e hz))))) b bp
    exact fun i j=>(paid i j e z hz).trans ((Finset.single_le_sum (fun j _=>cp i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _=>Finset.sum_nonneg (fun j _=>cp i j)) (Finset.mem_univ i)))
  have allTime(k:ℕ):∃b≥0,∀e z,z∈K e→‖iteratedFDeriv ℝ k (T₀ e) (t z)‖≤b:=by
    obtain ⟨b,bp,paid⟩:=allMetric (k+1)
    refine ⟨‖eAxis 0‖*b,mul_nonneg (norm_nonneg _) bp,?_⟩
    intro e z hz
    have df:ContDiffAt ℝ ∞ (fderiv ℝ (G e)) (t z):=((sm e).fderiv_of_isOpen oo (m:=∞) (by simp)).contDiffAt (oo.mem_nhds (evO (lv (kl e hz))))
    have est:=norm_iteratedFDeriv_clm_apply_const (c:=eAxis 0) df (by simp : (k:ℕ∞ω)≤∞)
    rw [norm_iteratedFDeriv_fderiv] at est
    exact est.trans (mul_le_mul_of_nonneg_left (paid e z hz) (norm_nonneg _))
  have price(k:ℕ):∃b≥0,∀e z,z∈K e→‖iteratedFDeriv ℝ k (c30rTod6ActualMaterialMetricSlopeTimeJet (G e)) z‖≤b:=by
    obtain ⟨b₁,p₁,h₁⟩:=sameMetricReadOnTheEventMK t G U₀ L O vo oo lc lv t.contDiff.contDiffOn evO sm K kl k (fun j _=>allMetric j)
    obtain ⟨b₂,p₂,h₂⟩:=sameMetricReadOnTheEventMK t T₀ U₀ L O vo oo lc lv t.contDiff.contDiffOn evO hs K kl k (fun j _=>allTime j)
    obtain ⟨b₃,p₃,h₃⟩:=fixedCompactDerivativePricesMK p U₀ L vo lc lv p.contDiff.contDiffOn k
    refine ⟨b₁+b₃+b₂,by linarith,?_⟩
    intro e z hz
    have zz:=vo.mem_nhds (lv (kl e hz))
    have a:ContDiffAt ℝ ∞ (G e∘t) z:=(Gs e).contDiffAt zz
    have b:ContDiffAt ℝ ∞ (T₀ e∘t) z:=(Ts e).contDiffAt zz
    have c:ContDiffAt ℝ ∞ p z:=p.contDiff.contDiffAt
    change ‖iteratedFDeriv ℝ k (fun x=>(((G e∘t) x,p x),(T₀ e∘t) x)) z‖≤_
    rw [iteratedFDeriv_prodMk (a.prodMk c) b (by simp),iteratedFDeriv_prodMk a c (by simp)]
    exact (multilinearPairMK _ _).trans (add_le_add ((multilinearPairMK _ _).trans (add_le_add (h₁ e z hz) (h₃ k le_rfl z (kl e hz)))) (h₂ e z hz))
  apply c30rTod6_the_same_actual_signed_four_current_and_original_nonstationary_time_source_have_common_all_finite_jet_prices_over_the_genuine_compact_metric_slope_and_time_chamber G U K o ku S T sc tc regular
  · exact fun e j hj=>((sm e).contDiffAt (oo.mem_nhds (evO (uv e hj)))).differentiableAt (by simp)
  · exact pos
  · exact inside
  · exact fun e=>(((Gs e).prodMk p.contDiff.contDiffOn).prodMk (Ts e)).mono (uv e)
  · intro n
    choose b bp paid using (fun j:Fin (n+1)=>price j.val)
    refine ⟨1+∑j,b j,le_add_of_nonneg_right (Finset.sum_nonneg (fun j _=>bp j)),?_⟩
    intro e z hz k kn
    let j:Fin (n+1):=⟨k,Nat.lt_succ_of_le kn⟩
    exact (paid j e z hz).trans ((Finset.single_le_sum (fun j _=>bp j) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))
end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod6_the_sixteen_actual_written_metric_entries_pay_the_full_nonlinear_four_current_and_source_in_every_finite_jet_on_their_own_material_pressure_chamber
