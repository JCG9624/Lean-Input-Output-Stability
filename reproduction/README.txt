Finite-window COP converse | Reproduction files
===============================================
The report targets Lean-Input-Output-Stability revision
ef842e458c443c9e7630bfa616b9499dce2ac620
https://github.com/JCG9624/Lean-Input-Output-Stability/tree/ef842e458c443c9e7630bfa616b9499dce2ac620

1. Read ../COP-Technical-Report.pdf. The .tex file is standalone. Compile twice
   with pdfLaTeX. All references and matrices are embedded.

2. From this directory, run
      python3 verify_four.py
   Only Python 3 and its standard library are needed. Compare the output to
   verification.txt. This is a separate exact-arithmetic computation for
   Andrey Kharitenko's plant, not a Lean proof of the specific plant.

   witness4.json stores P, Q and R for permutations of (0,1,2,3,4) in
   lexicographic order with first label smaller than last. Label 4 is the
   zero anchor. A permutation lists labels in increasing sample order.
   The other 60 R matrices follow by reversing both gap vectors.
   Coordinates are w=y/2 followed by x=s-w, oldest to newest.
   The checker tests exact positive pivots after shifting by 9000 I.
   It checks both the frequency polynomial identity and a two-frequency
   separating functional for the classical non-odd OZF class. No attempt
   is made to reproduce the specific rational matrices of the preprint.

3. The optional search in search/construct.py requires CVXPY, Clarabel
   and NumPy. To keep the supplied witness unchanged, run from search/
      python3 construct.py 4
   The resulting candidate in search/witness4.json may vary by solver
   version. Copy verify_four.py into search/ and run that copy to check it.
   A solver status alone is never the certificate.

4. The Lean audit logs are in lean-audit/. The project was rebuilt from
   the commit above using local copies of pinned packages via Lake's
   --packages option. The build log records project targets. To reproduce
   from GitHub follow p. 11. The Python files are supplemental material
   for this report and are not in the cited GitHub revision.

5. For the three-sample obstruction in ../COP-Duality.pdf, run
      python3 verify_three.py
   This prints the exact rational weights and checks the two-frequency
   identity. Compare the output with verification-three.txt.

6. For ../Periodic-Duality.pdf, run from the repository root
      lake build InputOutput
      lake env lean PeriodicAudit.lean
   Compare the axiom report with lean-audit/PeriodicAudit.txt. This
   additional audit covers the new module. The other audit logs refer to
   the base revision above. The quantitative gain estimate on page 3
   and numerical example on page 4 are proved on paper.
