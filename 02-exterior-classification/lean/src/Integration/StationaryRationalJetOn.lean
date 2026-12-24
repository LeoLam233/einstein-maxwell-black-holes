import integration_tod3.StationaryJetRat
import EINSTEIN_MAXWELL

/-! One open-domain witness for the whole spatial jet of each
coefficient family. The same rational expression reads the actual
field on a genuine pole-free germ at each spacetime point. -/
namespace EMClassification.Tod3.StationaryTransform
open Filter Set
open scoped Topology ContDiff BigOperators Polynomial
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def RationalJetOn (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (f : E→ℝ→ℝ) : Prop :=
  ∃ r : JetRat E, (∀ x∈U,r.reg n x) ∧
    ∀ x∈U,∀ s,D.eval x s≠0→f x s=r.eval D x s

theorem actual_ratJetOn_poly (D p : JetPoly E) (U : Set E) (n : ℕ∞ω)
    (hp : ∀ x∈U,p.reg n x) :
    RationalJetOn D U n (fun x s=>p.eval x s) :=
  ⟨JetRat.poly p,hp,fun _ _ _ _=>rfl⟩

theorem actual_ratJetOn_chart (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (f : E→ℝ)
    (hf : ∀ x∈U,ContDiffAt ℝ n f x) :
    RationalJetOn D U n (fun x _=>f x) :=
  actual_ratJetOn_poly D (JetPoly.chart f) U n hf

theorem actual_ratJetOn_const (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (a : ℝ) :
    RationalJetOn D U n (fun _ _=>a) :=
  actual_ratJetOn_chart D U n (fun _=>a) (fun _ _=>contDiffAt_const)

theorem actual_ratJetOn_parameter (D : JetPoly E) (U : Set E) (n : ℕ∞ω) :
    RationalJetOn D U n (fun _ s=>s) :=
  actual_ratJetOn_poly D JetPoly.parameter U n (fun _ _=>True.intro)

theorem actual_ratJetOn_denInv (D : JetPoly E) (U : Set E) (n : ℕ∞ω) :
    RationalJetOn D U n (fun x s=>(D.eval x s)⁻¹) :=
  ⟨JetRat.denInv,fun _ _=>True.intro,fun _ _ _ _=>rfl⟩

theorem actual_ratJetOn_congr (D : JetPoly E) (U : Set E) (n : ℕ∞ω) {f g : E→ℝ→ℝ}
    (hf : RationalJetOn D U n f)
    (h : ∀ x∈U,∀ s,D.eval x s≠0→f x s=g x s) :
    RationalJetOn D U n g := by
  obtain ⟨r,hr,hEq⟩ := hf
  exact ⟨r,hr,fun x hx s hs=>(h x hx s hs).symm.trans (hEq x hx s hs)⟩

theorem actual_ratJetOn_add (D : JetPoly E) (U : Set E) (n : ℕ∞ω) {f g : E→ℝ→ℝ}
    (hf : RationalJetOn D U n f) (hg : RationalJetOn D U n g) :
    RationalJetOn D U n (fun x s=>f x s+g x s) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨p,hp,ep⟩ := hg
  exact ⟨JetRat.add r p,fun x hx=>⟨hr x hx,hp x hx⟩,
    fun x hx s hs=>congrArg₂ (·+·) (er x hx s hs) (ep x hx s hs)⟩

theorem actual_ratJetOn_mul (D : JetPoly E) (U : Set E) (n : ℕ∞ω) {f g : E→ℝ→ℝ}
    (hf : RationalJetOn D U n f) (hg : RationalJetOn D U n g) :
    RationalJetOn D U n (fun x s=>f x s*g x s) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨p,hp,ep⟩ := hg
  exact ⟨JetRat.mul r p,fun x hx=>⟨hr x hx,hp x hx⟩,
    fun x hx s hs=>congrArg₂ (·*·) (er x hx s hs) (ep x hx s hs)⟩

theorem actual_ratJetOn_neg (D : JetPoly E) (U : Set E) (n : ℕ∞ω) {f : E→ℝ→ℝ}
    (hf : RationalJetOn D U n f) :
    RationalJetOn D U n (fun x s=> -f x s) := by
  obtain ⟨r,hr,er⟩ := hf
  exact ⟨JetRat.neg r,hr,fun x hx s hs=>congrArg Neg.neg (er x hx s hs)⟩

theorem actual_ratJetOn_sub (D : JetPoly E) (U : Set E) (n : ℕ∞ω) {f g : E→ℝ→ℝ}
    (hf : RationalJetOn D U n f) (hg : RationalJetOn D U n g) :
    RationalJetOn D U n (fun x s=>f x s-g x s) := by
  simpa only [sub_eq_add_neg] using actual_ratJetOn_add D U n hf (actual_ratJetOn_neg D U n hg)

theorem actual_ratJetOn_sum {J : Type*} (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (I : Finset J)
    (f : J→E→ℝ→ℝ) (hf : ∀ j∈I,RationalJetOn D U n (f j)) :
    RationalJetOn D U n (fun x s=>∑ j∈I,f j x s) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using actual_ratJetOn_const D U n 0
  | insert j I hj ih =>
    simpa only [Finset.sum_insert hj] using actual_ratJetOn_add D U n
      (hf j (Finset.mem_insert_self _ _)) (ih (fun k hk=>hf k (Finset.mem_insert_of_mem hk)))

theorem actual_ratJetOn_mono (D : JetPoly E) (U : Set E) (n m : ℕ∞ω) (f : E→ℝ→ℝ)
    (hm : m≤n) (hf : RationalJetOn D U n f) : RationalJetOn D U m f := by
  obtain ⟨r,hr,hEq⟩ := hf
  exact ⟨r,fun x hx=>actual_jetRat_reg_mono r n m x hm (hr x hx),hEq⟩

theorem actual_ratJetOn_spatial (D : JetPoly E) (U : Set E) (n : ℕ∞ω) (f : E→ℝ→ℝ)
    (v : E) (hU : IsOpen U) (hD : ∀ x∈U,D.reg (n+1) x)
    (hf : RationalJetOn D U (n+1) f) :
    RationalJetOn D U n (fun x s=>fderiv ℝ (fun y=>f y s) x v) := by
  obtain ⟨r,hr,hEq⟩ := hf
  refine ⟨r.jet D v,fun x hx=>actual_jetRat_reg_jet r D n x v (hr x hx) (hD x hx),?_⟩
  intro x hx s hs
  have hn : (1:ℕ∞ω)≤n+1 := by simp
  have Dreg1 := actual_jetPoly_reg_mono D (n+1) 1 x hn (hD x hx)
  have Dr := (actual_jetPoly_reg_eval D 1 x s Dreg1).continuousAt
  have hp : ∀ᶠ y in 𝓝 x,D.eval y s≠0 :=
    Dr.eventually (isOpen_compl_singleton.mem_nhds hs)
  have hu : ∀ᶠ y in 𝓝 x,y∈U := hU.mem_nhds hx
  have e : (fun y=>f y s)=ᶠ[𝓝 x] (fun y=>r.eval D y s) := by
    filter_upwards [hu,hp] with y hy hys
    exact hEq y hy s hys
  change fderiv ℝ (fun y=>f y s) x v = _
  rw [e.fderiv_eq]
  exact actual_jetRat_spatial_derivative r D x v s
    (actual_jetRat_reg_mono r (n+1) 1 x hn (hr x hx)) Dreg1 hs

theorem actual_ratJetOn_read (D : JetPoly E) (U : Set E) (n : ℕ∞ω)
    (f : E→ℝ→ℝ) (x : E) (hx : x∈U) (hf : RationalJetOn D U n f) :
    OverPolynomial (D.polynomial x) (f x) := by
  obtain ⟨r,_,hEq⟩ := hf
  refine polynomialOver_congr_entry _ (actual_jetRat_rational r D x) ?_
  intro s hs
  exact (hEq x hx s ((actual_jetPoly_eval_polynomial D x s).trans_ne hs)).symm

#print axioms actual_ratJetOn_spatial
#print axioms actual_ratJetOn_read
end
end EMClassification.Tod3.StationaryTransform

