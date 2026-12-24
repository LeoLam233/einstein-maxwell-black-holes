import C30RSeatSpin.OriginalPhysicalTheSameFiniteMeridianRootsAgreeInAllActualAngularRoomsAndProduceOneWholePositiveRegularRadius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Tactic.Linarith

/-! Compose the actual old logarithmic product with its own stationary
angular recut and regular radial inverse. The resulting positive room
is an open chart on the actual Q. Its inverse sends each (X¹,ζ) to the
literal old point, using the same corotating height and reference
angle; neither the height nor the original physical end is reselected. -/
namespace EMClassification.Tod3.SpinObstruction.C30RSeatSpin
open Set Function Filter
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem the_same_finite_corotating_meridian_and_regular_radius_give_one_actual_open_product_chart_on_the_original_orbit
    {Q C : Type*} [TopologicalSpace Q] [TopologicalSpace C]
    (e : OpenPartialHomeomorph Q (ℝ×C)) (a b c d : ℝ) (ab : a<b) (c0 : 0<c)
    (cd : c≤d) (cb : c≤Real.exp (-b)) (et : e.target=Ioi a×ˢ(univ:Set C))
    (P : ℝ→C→C) (Pc : Continuous (fun z : ℝ×C=>P z.1 z.2))
    (zero : ∀y,P 0 y=y) (add : ∀s t y,P (s+t) y=P s (P t y))
    (f h : ℝ×C→ℝ) (X w : ℝ×C→ℝ) :
    let V : Set (ℝ×C) := Ioi b×ˢ(univ:Set C)
    let W : Set (ℝ×C) := Ioo (0:ℝ) c×ˢ(univ:Set C)
    let U : Set (ℝ×C) := Ioo (0:ℝ) (Real.exp (-b))×ˢ(univ:Set C)
    let A := fun z : ℝ×C=>(z.1,P (f z) z.2)
    let R := fun z : ℝ×C=>(z.1,P (-h z) z.2)
    let G := fun z : ℝ×C=>(Real.exp (-z.1),(A z).2)
    let K := fun z : ℝ×C=>(-Real.log (w z),z.2)
    let F := fun z : ℝ×C=>(X (G z),(A z).2)
    ContinuousOn f V → ContinuousOn h V → EqOn (h∘A) f V → EqOn (f∘R) h V →
    ContinuousOn X U → (∀z∈U,z.1≤X z) → ContinuousOn w W →
    (∀z∈W,w z∈Ioo (0:ℝ) d ∧ w z≤z.1 ∧ X (w z,z.2)=z.1 ∧
      ∀r∈Ioo (0:ℝ) d,X (r,z.2)=z.1 → r=w z) →
    ∃ k : OpenPartialHomeomorph Q (ℝ×C),
      k.source=e.source∩e ⁻¹' (V∩F ⁻¹' W) ∧ k.target=W ∧
      (∀q,k q=F (e q)) ∧ (∀z,k.symm z=e.symm (R (K z))) := by
  intro V W U A R G K F fc hc hA fR Xc lo wc inv
  have vo : IsOpen V := isOpen_Ioi.prod isOpen_univ
  have wo : IsOpen W := isOpen_Ioo.prod isOpen_univ
  have vt : V⊆e.target := by
    intro z hz
    rw [et]
    exact ⟨ab.trans hz.1,hz.2⟩
  have Av : MapsTo A V V := fun z hz=>⟨hz.1,mem_univ _⟩
  have Rv : MapsTo R V V := fun z hz=>⟨hz.1,mem_univ _⟩
  have AR (z : ℝ×C) (hz : z∈V) : A (R z)=z := by
    refine Prod.ext ?_ ?_
    · rfl
    have eq : f (R z)=h z := fR hz
    change P (f (R z)) (P (-h z) z.2)=z.2
    rw [eq,←add,add_neg_cancel,zero]
  have RA (z : ℝ×C) (hz : z∈V) : R (A z)=z := by
    refine Prod.ext ?_ ?_
    · rfl
    have eq : h (A z)=f z := hA hz
    change P (-h (A z)) (P (f z) z.2)=z.2
    rw [eq,←add,neg_add_cancel,zero]
  have Ac : ContinuousOn A V := continuous_fst.continuousOn.prodMk
    (Pc.comp_continuousOn (fc.prodMk continuous_snd.continuousOn))
  have Rc : ContinuousOn R V := continuous_fst.continuousOn.prodMk
    (Pc.comp_continuousOn (hc.neg.prodMk continuous_snd.continuousOn))
  have Gc : ContinuousOn G V :=
    ((Real.continuous_exp.comp continuous_fst.neg).continuousOn).prodMk (continuous_snd.comp_continuousOn Ac)
  have Gu : MapsTo G V U := by
    intro z hz
    refine ⟨⟨Real.exp_pos _,Real.exp_lt_exp.mpr ?_⟩,mem_univ _⟩
    exact neg_lt_neg hz.1
  have Fc : ContinuousOn F V :=
    (Xc.comp Gc Gu).prodMk (continuous_snd.comp_continuousOn Ac)
  have Kc : ContinuousOn K W := by
    have M : MapsTo w W ({0}ᶜ : Set ℝ) := by
      intro z hz
      simpa only [mem_compl_iff,mem_singleton_iff] using (inv z hz).1.1.ne'
    exact (Real.continuousOn_log.comp wc M).neg.prodMk continuous_snd.continuousOn
  have Kv : MapsTo K W V := by
    intro z hz
    have wpos : 0<w z := (inv z hz).1.1
    have wlt : w z<Real.exp (-b) := ((inv z hz).2.1.trans_lt hz.1.2).trans_le cb
    have l : Real.log (w z)< -b := by
      apply Real.exp_lt_exp.mp
      rwa [Real.exp_log wpos]
    exact ⟨by change b < -Real.log (w z); linarith,mem_univ _⟩
  let S := V∩F ⁻¹' W
  have so : IsOpen S := Fc.isOpen_inter_preimage vo wo
  have F_RK (z : ℝ×C) (hz : z∈W) : F (R (K z))=z := by
    have ang := AR (K z) (Kv hz)
    have ang' : (A (R (K z))).2=(K z).2 := congrArg (fun p : ℝ×C=>p.2) ang
    have w0 : 0<w z := (inv z hz).1.1
    have r : G (R (K z))=(w z,z.2) := by
      apply Prod.ext
      · change Real.exp (-(-Real.log (w z)))=w z
        rw [neg_neg,Real.exp_log w0]
      · exact ang'
    exact Prod.ext ((congrArg X r).trans (inv z hz).2.2.1) ang'
  have RK_F (z : ℝ×C) (hz : z∈S) : R (K (F z))=z := by
    have G0 := Gu hz.1
    have Gd : (G z).1∈Ioo (0:ℝ) d :=
      ⟨G0.1.1,((lo _ G0).trans_lt hz.2.1.2).trans_le cd⟩
    have rad : (G z).1=w (F z) := (inv (F z) hz.2).2.2.2 _ Gd rfl
    have KFa : K (F z)=A z := by
      apply Prod.ext
      · change -Real.log (w (F z))=z.1
        rw [←rad]
        change -Real.log (Real.exp (-z.1))=z.1
        rw [Real.log_exp,neg_neg]
      · rfl
    rw [KFa,RA z hz.1]
  let e' : OpenPartialHomeomorph (ℝ×C) (ℝ×C) :=
    { toPartialEquiv :=
        { toFun := F
          invFun := R∘K
          source := S
          target := W
          map_source' := fun _ hz=>hz.2
          map_target' := fun z hz=>⟨Rv (Kv hz),by change F (R (K z))∈W; rwa [F_RK z hz]⟩
          left_inv' := RK_F
          right_inv' := F_RK }
      open_source := so
      open_target := wo
      continuousOn_toFun := Fc.mono inter_subset_left
      continuousOn_invFun := Rc.comp Kc Kv }
  refine ⟨e.trans e',rfl,?_,fun _=>rfl,fun _=>rfl⟩
  rw [OpenPartialHomeomorph.trans_target]
  ext z
  change (z∈W ∧ R (K z)∈e.target) ↔ z∈W
  exact ⟨And.left,fun hz=>⟨hz,vt (Rv (Kv hz))⟩⟩

#print axioms the_same_finite_corotating_meridian_and_regular_radius_give_one_actual_open_product_chart_on_the_original_orbit
end
end EMClassification.Tod3.SpinObstruction.C30RSeatSpin
